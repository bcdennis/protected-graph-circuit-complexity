/-
  Auto-emitted by discovery_engine/run_loop.py (Stage c)
  Candidate: pentagon_triangle_c3c5 (Pentagon-Triangle (C_5 cup_e C_3))
  Pure Lean 4.36.0 (`Init`/`Std` only, 0 sorry, 0 native_decide, standard axioms only)
-/
import GateKernel

namespace Admitted_pentagon_triangle_c3c5

open GateKernel

def graph_pentagon_triangle_c3c5 : FinGraph :=
  mkFinGraph 6 [(0, 1), (1, 2), (2, 0), (1, 3), (3, 4), (4, 5), (5, 2)] rfl

def cert_pentagon_triangle_c3c5 : DagCert where
  nodes := [
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0], [1], [2, 4], [3, 4]], need := 4, rule := .ess [0, 1, 2, 3, 4] },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4], [3, 5], [4, 5]], need := 8, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [0, 0, 1, 2, 3, 4] }) ({ cid := 1, perm := some [0, 0, 1, 2, 3, 4] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [0, 0, 1, 2, 3, 4] })) },
      { var := 1, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [0, 1, 2, 1, 4, 3] }) ({ cid := 1, perm := some [0, 1, 2, 1, 4, 3] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [0, 1, 2, 1, 4, 3] })) },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [0, 2, 2, 4, 1, 3] }) ({ cid := 1, perm := some [0, 2, 2, 4, 1, 3] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [0, 2, 2, 4, 1, 3] })) },
      { var := 3, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [2, 0, 4, 3, 3, 1] }) ({ cid := 1, perm := some [2, 0, 4, 3, 3, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [2, 0, 4, 3, 3, 1] })) },
      { var := 4, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [2, 4, 0, 3, 4, 1] }) ({ cid := 1, perm := some [2, 4, 0, 3, 4, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [2, 4, 0, 3, 4, 1] })) },
      { var := 5, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [4, 2, 3, 0, 1] }) ({ cid := 1, perm := some [4, 2, 3, 0, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [4, 2, 3, 0, 1] })) }
    ] },
  { cnf := [[0, 1], [0, 2], [1, 3], [4, 5], [2, 4, 6], [3, 5, 6]], need := 9, rule := .pin1 6 false ({ cid := 2, perm := none }) },
  { cnf := [[0, 2], [1, 3], [2, 3]], need := 4, rule := .noCherry [0, 1, 2, 3] },
  { cnf := [[0], [1], [2, 3]], need := 3, rule := .ess [0, 1, 2, 3] },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4], [3, 4]], need := 7, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 4, perm := some [0, 0, 1, 2, 3] }) ({ cid := 5, perm := some [0, 0, 1, 2, 3] })), fo2CtrlTrue := some (.p3 ({ cid := 4, perm := some [0, 0, 1, 2, 3] })) },
      { var := 1, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 4, perm := some [0, 1, 2, 1, 3] }) ({ cid := 5, perm := some [0, 1, 2, 1, 3] })), fo2CtrlTrue := some (.p3 ({ cid := 4, perm := some [0, 1, 2, 1, 3] })) },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 4, perm := some [0, 2, 2, 3, 1] }) ({ cid := 5, perm := some [0, 2, 2, 3, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 4, perm := some [0, 2, 2, 3, 1] })) },
      { var := 3, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 4, perm := some [2, 0, 3, 3, 1] }) ({ cid := 5, perm := some [2, 0, 3, 3, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 4, perm := some [2, 0, 3, 3, 1] })) },
      { var := 4, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 4, perm := some [2, 3, 0, 1] }) ({ cid := 5, perm := some [2, 3, 0, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 4, perm := some [2, 3, 0, 1] })) }
    ] },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4], [3, 4, 5]], need := 8, rule := .pin1 5 false ({ cid := 6, perm := none }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4, 6], [3, 5, 6]], need := 9, rule := .pin1 4 false ({ cid := 7, perm := some [0, 1, 2, 3, 4, 5, 4] }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 5, 6], [3, 5, 7], [4, 6, 7]], need := 11, rule := .split2 4 ({ cid := 3, perm := some [0, 1, 2, 3, 4, 6, 4, 5] }) ({ cid := 8, perm := some [0, 1, 2, 3, 4, 6, 4, 5] }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 5, 6], [4, 5, 7], [3, 6, 7, 8]], need := 12, rule := .pin1 8 false ({ cid := 9, perm := some [0, 1, 2, 3, 4, 6, 5, 7] }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [4, 5, 6], [2, 5, 7, 9], [3, 6, 8, 9]], need := 13, rule := .pin1 7 false ({ cid := 10, perm := some [0, 1, 2, 3, 4, 5, 7, 7, 8, 6] }) },
  { cnf := [[0, 1], [0, 2], [1, 3, 5], [4, 6, 7], [2, 6, 8, 10], [5, 7, 9, 10]], need := 14, rule := .pin1 3 false ({ cid := 11, perm := some [0, 1, 2, 3, 4, 3, 5, 6, 7, 8, 9] }) },
  { cnf := [[0, 1], [0, 2, 5], [1, 3, 6], [4, 7, 8], [5, 7, 9, 11], [6, 8, 10, 11]], need := 15, rule := .pin1 2 false ({ cid := 12, perm := some [0, 1, 2, 3, 4, 2, 5, 6, 7, 8, 9, 10] }) },
  { cnf := [[0, 4, 5], [1, 4, 6], [2, 5, 7], [3, 8, 9], [6, 8, 10, 12], [7, 9, 11, 12]], need := 16, rule := .pin1 0 false ({ cid := 13, perm := some [0, 2, 3, 4, 0, 1, 5, 6, 7, 8, 9, 10, 11] }) }
  ]
  root := [[0, 4, 5], [1, 4, 6], [2, 5, 7], [3, 8, 9], [6, 8, 10, 12], [7, 9, 11, 12]]
  target := 16

theorem admitted_pentagon_triangle_c3c5_phi : graph_pentagon_triangle_c3c5.phi = 16 := rfl

theorem admitted_pentagon_triangle_c3c5_lb : FcLB (protectedFn graph_pentagon_triangle_c3c5) 16 :=
  fcLB_of_relabel_equiv (perm := [3, 10, 11, 1, 0, 2, 8, 12, 9, 6, 4, 5, 7])
    (rfl : cnfEquiv (relabelCNF [3, 10, 11, 1, 0, 2, 8, 12, 9, 6, 4, 5, 7] (protectedCNF graph_pentagon_triangle_c3c5)) cert_pentagon_triangle_c3c5.root = true)
    (checkDagCert_sound (rfl : checkDagCert cert_pentagon_triangle_c3c5 = true))

theorem admitted_pentagon_triangle_c3c5_ub : MonUB (protectedFn graph_pentagon_triangle_c3c5) 16 :=
  protectedFn_monUB_of_matching (by decide) (isMatching_of_check (M := [2, 3, 5]) rfl)

theorem admitted_pentagon_triangle_c3c5_exact : ExactComplexity (protectedFn graph_pentagon_triangle_c3c5) 16 :=
  exactComplexity_of_bounds admitted_pentagon_triangle_c3c5_lb admitted_pentagon_triangle_c3c5_ub

end Admitted_pentagon_triangle_c3c5
