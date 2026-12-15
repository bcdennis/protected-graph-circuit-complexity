/-
  Auto-emitted by discovery_engine/run_loop.py (Stage c)
  Candidate: house_h5 (House (H_5))
  Pure Lean 4.36.0 (`Init`/`Std` only, 0 sorry, 0 native_decide, standard axioms only)
-/
import GateKernel

namespace Admitted_house_h5

open GateKernel

def graph_house_h5 : FinGraph :=
  mkFinGraph 5 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)] rfl

def cert_house_h5 : DagCert where
  nodes := [
  { cnf := [[0, 2], [1, 3], [2, 3]], need := 4, rule := .noCherry [0, 1, 2, 3] },
  { cnf := [[0], [1], [2, 3]], need := 3, rule := .ess [0, 1, 2, 3] },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4], [3, 4]], need := 7, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [0, 0, 1, 2, 3] }) ({ cid := 1, perm := some [0, 0, 1, 2, 3] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [0, 0, 1, 2, 3] })) },
      { var := 1, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [0, 1, 2, 1, 3] }) ({ cid := 1, perm := some [0, 1, 2, 1, 3] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [0, 1, 2, 1, 3] })) },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [0, 2, 2, 3, 1] }) ({ cid := 1, perm := some [0, 2, 2, 3, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [0, 2, 2, 3, 1] })) },
      { var := 3, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [2, 0, 3, 3, 1] }) ({ cid := 1, perm := some [2, 0, 3, 3, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [2, 0, 3, 3, 1] })) },
      { var := 4, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 0, perm := some [2, 3, 0, 1] }) ({ cid := 1, perm := some [2, 3, 0, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 0, perm := some [2, 3, 0, 1] })) }
    ] },
  { cnf := [[0, 1], [0, 2], [3, 4], [1, 3, 5], [2, 4, 5]], need := 8, rule := .pin1 5 false ({ cid := 2, perm := none }) },
  { cnf := [[0, 1], [0, 2], [1, 4, 5], [2, 4, 6], [3, 5, 6]], need := 9, rule := .pin1 3 false ({ cid := 3, perm := some [0, 1, 2, 3, 5, 3, 4] }) },
  { cnf := [[0, 1], [0, 2, 4], [1, 5, 6], [3, 5, 7], [4, 6, 7]], need := 10, rule := .pin1 2 false ({ cid := 4, perm := some [0, 1, 2, 3, 2, 5, 4, 6] }) },
  { cnf := [[0, 2], [1, 3], [0, 1, 5], [2, 4, 6], [3, 5, 6]], need := 9, rule := .pin1 4 false ({ cid := 3, perm := some [1, 3, 0, 4, 4, 5, 2] }) },
  { cnf := [[0, 1], [0, 4, 5], [1, 4, 6], [2, 5, 7], [3, 6, 7]], need := 10, rule := .pin1 2 false ({ cid := 6, perm := some [1, 3, 2, 4, 5, 0, 6, 2] }) },
  { cnf := [[0], [1]], need := 1, rule := .ess [0, 1] },
  { cnf := [[0, 1]], need := 1, rule := .ess [0, 1] },
  { cnf := [[0, 1], [0, 2], [1, 2]], need := 4, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 8, perm := some [0, 0, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 9, perm := some [0, 0, 1] })) },
      { var := 1, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 8, perm := some [0, 1, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 9, perm := some [0, 1, 1] })) },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 8, perm := none })), fo2CtrlTrue := some (.p3 ({ cid := 9, perm := none })) }
    ] },
  { cnf := [[0, 1], [0, 2], [1, 2, 3]], need := 5, rule := .pin1 3 false ({ cid := 10, perm := none }) },
  { cnf := [[0, 1], [0, 2, 4], [1, 3, 4]], need := 6, rule := .pin1 2 false ({ cid := 11, perm := some [0, 1, 2, 3, 2] }) },
  { cnf := [[0, 3, 4], [1, 3, 5], [2, 4, 5]], need := 7, rule := .pin1 0 false ({ cid := 12, perm := some [0, 2, 3, 0, 1, 4] }) },
  { cnf := [[0, 1], [1, 4, 5], [2, 4, 6], [3, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 13, perm := some [0, 0, 1, 2, 3, 4, 5] }) },
  { cnf := [[0, 1], [2, 3], [1, 2, 5], [3, 4, 5]], need := 7, rule := .pin1 0 true ({ cid := 12, perm := some [0, 2, 0, 1, 3, 4] }) },
  { cnf := [[0], [1, 2], [3, 4], [2, 3, 6], [4, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 15, perm := some [0, 0, 1, 2, 3, 4, 5] }) },
  { cnf := [[0, 2], [1, 3], [4, 5], [2, 4, 6], [3, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 15, perm := some [0, 0, 4, 1, 3, 2, 5] }) },
  { cnf := [[0], [1, 3], [2, 4], [3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 5], [4, 5]], need := 7, rule := .split2 0 ({ cid := 18, perm := some [0, 1, 0, 3, 2, 4] }) ({ cid := 19, perm := some [0, 0, 1, 2, 3, 4] }) },
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 5], [4, 5, 6]], need := 8, rule := .pin1 6 false ({ cid := 20, perm := none }) },
  { cnf := [[0, 2], [1, 3], [2, 3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0, 3], [1, 4], [2, 5], [3, 4, 5]], need := 7, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := some ({ cid := 22, perm := some [0, 0, 1, 4, 2, 3] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 22, perm := some [0, 0, 1, 4, 2, 3] })), fo2CtrlTrue := none },
      { var := 1, ctrlFalse := none, ctrlTrue := some ({ cid := 22, perm := some [0, 1, 1, 2, 4, 3] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 22, perm := some [0, 1, 1, 2, 4, 3] })), fo2CtrlTrue := none },
      { var := 2, ctrlFalse := none, ctrlTrue := some ({ cid := 22, perm := some [0, 1, 2, 2, 3, 4] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 22, perm := some [0, 1, 2, 2, 3, 4] })), fo2CtrlTrue := none },
      { var := 3, ctrlFalse := some ({ cid := 18, perm := some [0, 1, 2, 3, 3, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 18, perm := some [0, 1, 2, 3, 3, 4] })) },
      { var := 4, ctrlFalse := some ({ cid := 18, perm := some [1, 0, 2, 3, 4, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 18, perm := some [1, 0, 2, 3, 4, 4] })) },
      { var := 5, ctrlFalse := some ({ cid := 18, perm := some [1, 2, 0, 3, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 18, perm := some [1, 2, 0, 3, 4] })) }
    ] },
  { cnf := [[0, 3], [1, 4], [2, 5], [3, 6], [4, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 23, perm := some [0, 0, 1, 2, 3, 4, 5] }) },
  { cnf := [[0, 2], [1, 3], [2, 5, 6], [3, 5, 7], [4, 6, 7]], need := 10, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := some ({ cid := 14, perm := some [0, 0, 2, 1, 3, 4, 6, 5] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 14, perm := some [0, 0, 2, 1, 3, 4, 6, 5] })), fo2CtrlTrue := none },
      { var := 1, ctrlFalse := none, ctrlTrue := some ({ cid := 14, perm := some [0, 1, 1, 2, 3, 4, 5, 6] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 14, perm := some [0, 1, 1, 2, 3, 4, 5, 6] })), fo2CtrlTrue := none },
      { var := 2, ctrlFalse := some ({ cid := 16, perm := some [0, 1, 2, 2, 5, 3, 4, 6] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 16, perm := some [0, 1, 2, 2, 5, 3, 4, 6] })) },
      { var := 3, ctrlFalse := some ({ cid := 16, perm := some [1, 0, 2, 3, 5, 3, 6, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 16, perm := some [1, 0, 2, 3, 5, 3, 6, 4] })) },
      { var := 4, ctrlFalse := some ({ cid := 17, perm := some [0, 1, 2, 3, 4, 6, 4, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 17, perm := some [0, 1, 2, 3, 4, 6, 4, 5] })) },
      { var := 5, ctrlFalse := some ({ cid := 21, perm := some [0, 1, 2, 3, 6, 5, 4, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 21, perm := some [0, 1, 2, 3, 6, 5, 4, 5] })) },
      { var := 6, ctrlFalse := some ({ cid := 24, perm := some [0, 1, 3, 4, 2, 6, 6, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 24, perm := some [0, 1, 3, 4, 2, 6, 6, 5] })) },
      { var := 7, ctrlFalse := some ({ cid := 24, perm := some [1, 0, 4, 3, 2, 6, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 24, perm := some [1, 0, 4, 3, 2, 6, 5] })) }
    ] },
  { cnf := [[0], [1, 2], [1, 3], [2, 3, 4]], need := 6, rule := .pin1 0 true ({ cid := 11, perm := some [0, 0, 1, 2, 3] }) },
  { cnf := [[0, 2], [1, 3], [1, 4], [2, 3, 4]], need := 6, rule := .pin1 0 true ({ cid := 11, perm := some [0, 0, 3, 1, 2] }) },
  { cnf := [[0, 1], [1, 3], [2, 4], [2, 5], [3, 4, 5]], need := 8, rule := .split2 0 ({ cid := 26, perm := some [0, 0, 1, 4, 2, 3] }) ({ cid := 27, perm := some [0, 0, 1, 2, 3, 4] }) },
  { cnf := [[0, 1], [1, 2], [3, 4], [2, 3, 6], [4, 5, 6]], need := 9, rule := .pin1 5 false ({ cid := 28, perm := some [0, 1, 3, 4, 2, 5, 5] }) },
  { cnf := [[0, 1], [2, 3], [1, 4, 6], [2, 5, 7], [3, 6, 7]], need := 10, rule := .pin1 4 false ({ cid := 29, perm := some [0, 1, 4, 3, 4, 5, 2, 6] }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[1, 2], [0, 3], [1, 4], [2, 5], [3, 4, 5]], need := 7, rule := .split2 0 ({ cid := 18, perm := some [0, 3, 4, 0, 1, 2] }) ({ cid := 31, perm := some [0, 0, 1, 4, 2, 3] }) },
  { cnf := [[0, 1], [2, 4], [3, 5], [1, 2, 3], [4, 5, 6]], need := 9, rule := .split2 6 ({ cid := 32, perm := some [0, 3, 4, 5, 1, 2] }) ({ cid := 23, perm := some [0, 3, 4, 5, 1, 2] }) },
  { cnf := [[0, 1], [2, 3], [1, 2, 6], [3, 4, 7], [5, 6, 7]], need := 10, rule := .pin1 5 false ({ cid := 33, perm := some [0, 1, 2, 4, 6, 5, 3, 5] }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4], [3, 4, 5]], need := 8, rule := .pin1 5 false ({ cid := 2, perm := none }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 4, 6], [3, 5, 6]], need := 9, rule := .pin1 4 false ({ cid := 35, perm := some [0, 1, 2, 3, 4, 5, 4] }) },
  { cnf := [[0, 2], [1, 3], [0, 1, 4], [2, 5, 7], [3, 6, 7]], need := 10, rule := .pin1 4 false ({ cid := 36, perm := some [0, 1, 2, 3, 4, 4, 5, 6] }) },
  { cnf := [[0, 3, 4], [1, 3, 5], [2, 6, 7], [4, 6, 8], [5, 7, 8]], need := 12, rule := .firstGate [
      { var := 0, ctrlFalse := some ({ cid := 5, perm := some [0, 2, 3, 0, 1, 4, 5, 7, 6] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 5, perm := some [0, 2, 3, 0, 1, 4, 5, 7, 6] })) },
      { var := 1, ctrlFalse := some ({ cid := 5, perm := some [2, 1, 3, 0, 4, 1, 7, 5, 6] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 5, perm := some [2, 1, 3, 0, 4, 1, 7, 5, 6] })) },
      { var := 2, ctrlFalse := some ({ cid := 7, perm := some [2, 3, 2, 7, 5, 6, 0, 1, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 7, perm := some [2, 3, 2, 7, 5, 6, 0, 1, 4] })) },
      { var := 3, ctrlFalse := some ({ cid := 25, perm := some [0, 1, 4, 3, 2, 3, 6, 7, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 25, perm := some [0, 1, 4, 3, 2, 3, 6, 7, 5] })) },
      { var := 4, ctrlFalse := some ({ cid := 30, perm := some [0, 4, 5, 1, 4, 6, 2, 7, 3] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 30, perm := some [0, 4, 5, 1, 4, 6, 2, 7, 3] })) },
      { var := 5, ctrlFalse := some ({ cid := 30, perm := some [4, 0, 5, 1, 6, 5, 7, 2, 3] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 30, perm := some [4, 0, 5, 1, 6, 5, 7, 2, 3] })) },
      { var := 6, ctrlFalse := some ({ cid := 34, perm := some [4, 5, 0, 7, 3, 6, 6, 1, 2] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 34, perm := some [4, 5, 0, 7, 3, 6, 6, 1, 2] })) },
      { var := 7, ctrlFalse := some ({ cid := 34, perm := some [5, 4, 0, 7, 6, 3, 1, 7, 2] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 34, perm := some [5, 4, 0, 7, 6, 3, 1, 7, 2] })) },
      { var := 8, ctrlFalse := some ({ cid := 37, perm := some [5, 6, 4, 7, 2, 3, 0, 1] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 37, perm := some [5, 6, 4, 7, 2, 3, 0, 1] })) }
    ] },
  { cnf := [[0, 3, 4], [1, 3, 6], [2, 5, 7], [4, 5, 8], [6, 7, 8, 9]], need := 13, rule := .pin1 9 false ({ cid := 38, perm := some [0, 1, 2, 3, 4, 6, 5, 7, 8] }) },
  { cnf := [[0, 3, 4], [1, 3, 5], [2, 6, 7], [4, 6, 8, 10], [5, 7, 9, 10]], need := 14, rule := .pin1 8 false ({ cid := 39, perm := some [0, 1, 2, 3, 4, 6, 5, 7, 8, 9, 8] }) }
  ]
  root := [[0, 3, 4], [1, 3, 5], [2, 6, 7], [4, 6, 8, 10], [5, 7, 9, 10]]
  target := 14

theorem admitted_house_h5_phi : graph_house_h5.phi = 14 := rfl

theorem admitted_house_h5_lb : FcLB (protectedFn graph_house_h5) 14 :=
  fcLB_of_relabel_equiv (perm := [9, 8, 0, 1, 2, 10, 4, 3, 5, 7, 6])
    (rfl : cnfEquiv (relabelCNF [9, 8, 0, 1, 2, 10, 4, 3, 5, 7, 6] (protectedCNF graph_house_h5)) cert_house_h5.root = true)
    (checkDagCert_sound (rfl : checkDagCert cert_house_h5 = true))

theorem admitted_house_h5_ub : MonUB (protectedFn graph_house_h5) 14 :=
  protectedFn_monUB_of_matching (by decide) (isMatching_of_check (M := [0, 2]) rfl)

theorem admitted_house_h5_exact : ExactComplexity (protectedFn graph_house_h5) 14 :=
  exactComplexity_of_bounds admitted_house_h5_lb admitted_house_h5_ub

end Admitted_house_h5
