#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Prototype: Routing-state exploration + SMT feasibility check (BGP, 3 routers).

Network:
  Routers: R1, R2, R3 (R3 originates prefix p)
  Links:   triangle (R1-R2, R1-R3, R2-R3)
Policy (local preference):
  - R1 prefers via R2 over direct via R3
  - R2 prefers via R1 over direct via R3
This creates two possible stable routing states:
  A) R1 direct (via R3), R2 via R1
  B) R2 direct (via R3), R1 via R2
Operator-specified property (checked outside the solver):
  - "R1 should choose the direct route via R3"
    => State (B) is a counterexample.

Requirements:
  pip install z3-solver
"""

from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, List, Tuple, Optional

from z3 import (
    Solver, Int, BitVec, Bool, And, Or, Not, Implies, If,
    BitVecVal, IntVal, sat, unsat
)


# ----------------------------
# IDs / helpers
# ----------------------------
NONE = 0
R1, R2, R3 = 1, 2, 3

ROUTER_NAME = {NONE: "None", R1: "R1", R2: "R2", R3: "R3"}

# Bitmask width for AS-path set (small toy => 8 bits is enough)
BVW = 8
BIT = {
    R1: BitVecVal(1 << R1, BVW),
    R2: BitVecVal(1 << R2, BVW),
    R3: BitVecVal(1 << R3, BVW),
}

def fmt_choice(x: int) -> str:
    return ROUTER_NAME.get(x, f"#{x}")

def model_int(m, v) -> int:
    return int(m[v].as_long())

def model_bv(m, v) -> int:
    return int(m[v].as_long())


# ----------------------------
# Encoding
# ----------------------------
@dataclass(frozen=True)
class ToySpec:
    # Preferred neighbor for each router (local-pref higher)
    preferred: Dict[int, int]
    # Other neighbor (fallback)
    other: Dict[int, int]

def build_solver(spec: ToySpec) -> Tuple[Solver, Dict[int, Int], Dict[int, BitVec]]:
    """
    Build base encoding Φ_stable(config, topology, protocol semantics).
    Partial routing state S will be added later as equalities on best[r].
    """
    s = Solver()

    # Variables: best next-hop choice and AS-path bitmask set
    best = {
        R1: Int("best_R1"),
        R2: Int("best_R2"),
        R3: Int("best_R3"),
    }
    pathmask = {
        R1: BitVec("mask_R1", BVW),
        R2: BitVec("mask_R2", BVW),
        R3: BitVec("mask_R3", BVW),
    }

    # Domain constraints (topology)
    # R1 can choose: NONE, via R2, or direct via R3
    s.add(Or(best[R1] == NONE, best[R1] == R2, best[R1] == R3))
    # R2 can choose: NONE, via R1, or direct via R3
    s.add(Or(best[R2] == NONE, best[R2] == R1, best[R2] == R3))
    # R3 is the origin (fixed)
    s.add(best[R3] == R3)

    # Origin's pathmask contains itself
    s.add(pathmask[R3] == BIT[R3])

    # Propagation + loop-prevention + recursive mask construction
    # If router r chooses next-hop u, then:
    #  - u must have a route (best[u] != NONE)
    #  - r must not appear in u's AS-path set (loop prevention)
    #  - r's AS-path set = u's set ∪ {r}
    def add_router_semantics(r: int, n1: int, n2: int):
        bit_r = BIT[r]

        # NONE => empty mask
        s.add(Implies(best[r] == NONE, pathmask[r] == BitVecVal(0, BVW)))

        for u in [n1, n2]:
            # If choose u, u must have a route
            s.add(Implies(best[r] == u, best[u] != NONE))
            # loop prevention: r not in u's path set
            s.add(Implies(best[r] == u, (pathmask[u] & bit_r) == BitVecVal(0, BVW)))
            # path update
            s.add(Implies(best[r] == u, pathmask[r] == (pathmask[u] | bit_r)))

        # If best[r] is neither NONE nor neighbor (should be impossible by domain),
        # constraints will make it UNSAT.

    add_router_semantics(R1, R2, R3)
    add_router_semantics(R2, R1, R3)

    # Best-route selection (policy / config semantics) as deterministic rule:
    # If preferred is feasible => choose preferred
    # else if other feasible => choose other
    # else => choose NONE
    #
    # Feasible(r <- u) means:
    #  - u has a route (best[u] != NONE)
    #  - r not in u's path set (loop prevention)
    def add_selection_rule(r: int):
        pref = spec.preferred[r]
        oth = spec.other[r]
        bit_r = BIT[r]

        feas_pref = And(best[pref] != NONE, (pathmask[pref] & bit_r) == BitVecVal(0, BVW))
        feas_oth  = And(best[oth]  != NONE, (pathmask[oth]  & bit_r) == BitVecVal(0, BVW))

        s.add(best[r] == If(feas_pref, IntVal(pref),
                            If(feas_oth, IntVal(oth),
                               IntVal(NONE))))

    add_selection_rule(R1)
    add_selection_rule(R2)

    return s, best, pathmask


# ----------------------------
# Operator-specified property (checked outside SMT)
# ----------------------------
def violates_property(best_assign: Dict[int, int]) -> bool:
    """
    Example property:
      R1 should choose the direct route via R3.
    Violation if R1 chooses via R2.
    """
    return best_assign[R1] == R2


# ----------------------------
# Explorer (ICNP-style baseline DFS over best-route choices)
# ----------------------------
@dataclass
class SearchStats:
    checks: int = 0
    sat_nodes: int = 0
    unsat_nodes: int = 0

def explore(
    solver: Solver,
    best_vars: Dict[int, Int],
    order: List[int],
    candidates: Dict[int, List[int]],
    verbose: bool = True,
) -> Tuple[bool, Optional[Dict[int, int]], SearchStats]:
    """
    DFS over partial assignments S:
      - Fix best[r] for routers in 'order'
      - After each fix, call solver.check() (feasibility oracle)
      - At leaves, evaluate operator property on the returned stable state
    """
    stats = SearchStats()

    def dfs(i: int, partial: Dict[int, int]) -> Tuple[bool, Optional[Dict[int, int]]]:
        if i == len(order):
            # Leaf: ask solver for a stable routing state consistent with S
            stats.checks += 1
            res = solver.check()
            if res != sat:
                stats.unsat_nodes += 1
                return False, None
            stats.sat_nodes += 1

            m = solver.model()
            best_assign = {
                R1: model_int(m, best_vars[R1]),
                R2: model_int(m, best_vars[R2]),
                R3: model_int(m, best_vars[R3]),
            }

            if verbose:
                print("\n[LEAF SAT] stable routing state found:")
                print(f"  best[R1] = {fmt_choice(best_assign[R1])}")
                print(f"  best[R2] = {fmt_choice(best_assign[R2])}")
                print(f"  best[R3] = {fmt_choice(best_assign[R3])} (origin)")

            if violates_property(best_assign):
                if verbose:
                    print("  => PROPERTY VIOLATION: counterexample found.")
                return True, best_assign

            if verbose:
                print("  => property holds on this stable state. Continue search.")
            return False, None

        r = order[i]
        for choice in candidates[r]:
            solver.push()
            solver.add(best_vars[r] == choice)
            partial[r] = choice

            stats.checks += 1
            res = solver.check()
            if res == sat:
                stats.sat_nodes += 1
                if verbose:
                    print(f"[SAT]  partial S: " +
                          ", ".join([f"best[{fmt_choice(rr)}]={fmt_choice(partial[rr])}" for rr in partial]))
                found, ce = dfs(i + 1, partial)
                solver.pop()
                partial.pop(r, None)
                if found:
                    return True, ce
            else:
                stats.unsat_nodes += 1
                if verbose:
                    print(f"[UNSAT] partial S pruned: " +
                          ", ".join([f"best[{fmt_choice(rr)}]={fmt_choice(partial[rr])}" for rr in partial]))
                solver.pop()
                partial.pop(r, None)

        return False, None

    found, ce = dfs(0, {})
    return found, ce, stats


def main():
    # Toy config (local preference) captured via deterministic selection rule:
    # - R1 prefers via R2 (preferred) over direct via R3 (other)
    # - R2 prefers via R1 (preferred) over direct via R3 (other)
    spec = ToySpec(
        preferred={R1: R2, R2: R1},
        other={R1: R3, R2: R3},
    )

    solver, best_vars, pathmask_vars = build_solver(spec)

    # ICNP-style baseline order: choose a fixed router ordering (here: R1 then R2)
    order = [R1, R2]

    # Branching candidates: try preferred, then other, then NONE
    candidates = {
        R1: [R2, R3, NONE],
        R2: [R1, R3, NONE],
    }

    print("=== Toy routing-state exploration with SMT feasibility check ===")
    print("Property: R1 should choose the direct route via R3.\n")

    found, ce, stats = explore(
        solver=solver,
        best_vars=best_vars,
        order=order,
        candidates=candidates,
        verbose=True
    )

    print("\n=== Summary ===")
    print(f"SMT checks: {stats.checks}")
    print(f"SAT nodes : {stats.sat_nodes}")
    print(f"UNSAT prunes: {stats.unsat_nodes}")

    if found and ce is not None:
        print("\nCounterexample stable routing state:")
        print(f"  best[R1] = {fmt_choice(ce[R1])}")
        print(f"  best[R2] = {fmt_choice(ce[R2])}")
        print(f"  best[R3] = {fmt_choice(ce[R3])} (origin)")
    else:
        print("\nNo counterexample found (property holds for all stable states under this model).")


if __name__ == "__main__":
    main()
