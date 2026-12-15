/-
  Auto-emitted by discovery_engine/run_loop.py (Stage c)
  Candidate: dart_da5 (Dart (Da_5))
  Pure Lean 4.36.0 (`Init`/`Std` only, 0 sorry, 0 native_decide, standard axioms only)
-/
import GateKernel

namespace Admitted_dart_da5

open GateKernel

def graph_dart_da5 : FinGraph :=
  mkFinGraph 5 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (0, 4)] rfl

def cert_dart_da5 : DagCert where
  nodes := [
  { cnf := [[0], [1, 3], [2, 3]], need := 3, rule := .ess [0, 1, 2, 3] },
  { cnf := [[0, 1], [1, 2, 3]], need := 3, rule := .ess [0, 1, 2, 3] },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 3]], need := 3, rule := .ess [0, 1, 2, 3] },
  { cnf := [[0, 1], [2, 3]], need := 3, rule := .ess [0, 1, 2, 3] },
  { cnf := [[0, 1], [2, 3], [0, 2, 4], [1, 3, 4]], need := 6, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 0, perm := some [0, 0, 3, 1, 2] })), fo2CtrlTrue := some (.p3 ({ cid := 1, perm := some [0, 2, 0, 1, 3] })) },
      { var := 1, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 0, perm := some [0, 1, 1, 3, 2] })), fo2CtrlTrue := some (.p3 ({ cid := 1, perm := some [2, 1, 1, 0, 3] })) },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 0, perm := some [3, 1, 2, 0, 2] })), fo2CtrlTrue := some (.p3 ({ cid := 1, perm := some [0, 1, 2, 2, 3] })) },
      { var := 3, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 0, perm := some [1, 3, 0, 3, 2] })), fo2CtrlTrue := some (.p3 ({ cid := 1, perm := some [1, 0, 2, 3, 3] })) },
      { var := 4, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 2, perm := none })), fo2CtrlTrue := some (.p3 ({ cid := 3, perm := none })) }
    ] },
  { cnf := [[0], [1]], need := 1, rule := .ess [0, 1] },
  { cnf := [[0, 1]], need := 1, rule := .ess [0, 1] },
  { cnf := [[0, 1], [0, 2], [1, 2]], need := 4, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 5, perm := some [0, 0, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 6, perm := some [0, 0, 1] })) },
      { var := 1, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 5, perm := some [0, 1, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 6, perm := some [0, 1, 1] })) },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 5, perm := none })), fo2CtrlTrue := some (.p3 ({ cid := 6, perm := none })) }
    ] },
  { cnf := [[0, 1], [0, 2], [1, 2, 3]], need := 5, rule := .pin1 3 false ({ cid := 7, perm := none }) },
  { cnf := [[0, 1], [0, 2, 4], [1, 3, 4]], need := 6, rule := .pin1 2 false ({ cid := 8, perm := some [0, 1, 2, 3, 2] }) },
  { cnf := [[0, 1], [0, 3, 4], [1, 3, 5], [2, 4, 5]], need := 8, rule := .split2 2 ({ cid := 4, perm := some [0, 1, 2, 4, 2, 3] }) ({ cid := 9, perm := some [0, 1, 2, 4, 2, 3] }) },
  { cnf := [[0, 1], [0, 3, 4], [2, 3, 5], [1, 4, 5, 6]], need := 9, rule := .pin1 6 false ({ cid := 10, perm := some [0, 1, 2, 4, 3, 5] }) },
  { cnf := [[0, 1], [2, 3, 4], [0, 3, 5, 7], [1, 4, 6, 7]], need := 10, rule := .pin1 5 false ({ cid := 11, perm := some [0, 1, 2, 3, 5, 5, 6, 4] }) },
  { cnf := [[0, 2, 3], [1, 4, 5], [2, 4, 6, 8], [3, 5, 7, 8]], need := 11, rule := .pin1 0 false ({ cid := 12, perm := some [0, 2, 0, 1, 3, 4, 5, 6, 7] }) },
  { cnf := [[0, 2, 4], [1, 3, 5], [2, 3, 6], [4, 5, 6, 7]], need := 10, rule := .pin1 0 false ({ cid := 11, perm := some [0, 2, 0, 3, 1, 5, 4, 6] }) },
  { cnf := [[0], [1, 3, 5], [2, 4, 6], [3, 4, 7], [5, 6, 7, 8]], need := 11, rule := .pin1 0 true ({ cid := 14, perm := some [0, 0, 1, 2, 3, 4, 5, 6, 7] }) },
  { cnf := [[0, 1], [2, 3], [4, 5, 6], [1, 2, 5, 8], [3, 6, 7, 8]], need := 11, rule := .pin1 0 true ({ cid := 12, perm := some [0, 5, 0, 1, 2, 3, 4, 6, 7] }) },
  { cnf := [[0, 3, 4], [1, 3, 5], [2, 4, 5]], need := 7, rule := .pin1 0 false ({ cid := 9, perm := some [0, 2, 3, 0, 1, 4] }) },
  { cnf := [[0, 1], [1, 4, 5], [2, 4, 6], [3, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 17, perm := some [0, 0, 1, 2, 3, 4, 5] }) },
  { cnf := [[0, 1], [2, 3], [1, 2, 5], [3, 4, 5]], need := 7, rule := .pin1 0 true ({ cid := 9, perm := some [0, 2, 0, 1, 3, 4] }) },
  { cnf := [[0], [1, 2], [3, 4], [2, 3, 6], [4, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 19, perm := some [0, 0, 1, 2, 3, 4, 5] }) },
  { cnf := [[0, 2], [1, 3], [4, 5], [2, 4, 6], [3, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 19, perm := some [0, 0, 4, 1, 3, 2, 5] }) },
  { cnf := [[0], [1, 3], [2, 4], [3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 5], [4, 5]], need := 7, rule := .split2 0 ({ cid := 22, perm := some [0, 1, 0, 3, 2, 4] }) ({ cid := 23, perm := some [0, 0, 1, 2, 3, 4] }) },
  { cnf := [[0, 2], [1, 3], [2, 4], [3, 5], [4, 5, 6]], need := 8, rule := .pin1 6 false ({ cid := 24, perm := none }) },
  { cnf := [[0, 2], [1, 3], [2, 3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[0, 3], [1, 4], [2, 5], [3, 4, 5]], need := 7, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := some ({ cid := 26, perm := some [0, 0, 1, 4, 2, 3] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 26, perm := some [0, 0, 1, 4, 2, 3] })), fo2CtrlTrue := none },
      { var := 1, ctrlFalse := none, ctrlTrue := some ({ cid := 26, perm := some [0, 1, 1, 2, 4, 3] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 26, perm := some [0, 1, 1, 2, 4, 3] })), fo2CtrlTrue := none },
      { var := 2, ctrlFalse := none, ctrlTrue := some ({ cid := 26, perm := some [0, 1, 2, 2, 3, 4] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 26, perm := some [0, 1, 2, 2, 3, 4] })), fo2CtrlTrue := none },
      { var := 3, ctrlFalse := some ({ cid := 22, perm := some [0, 1, 2, 3, 3, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 22, perm := some [0, 1, 2, 3, 3, 4] })) },
      { var := 4, ctrlFalse := some ({ cid := 22, perm := some [1, 0, 2, 3, 4, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 22, perm := some [1, 0, 2, 3, 4, 4] })) },
      { var := 5, ctrlFalse := some ({ cid := 22, perm := some [1, 2, 0, 3, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 22, perm := some [1, 2, 0, 3, 4] })) }
    ] },
  { cnf := [[0, 3], [1, 4], [2, 5], [3, 6], [4, 5, 6]], need := 8, rule := .pin1 0 true ({ cid := 27, perm := some [0, 0, 1, 2, 3, 4, 5] }) },
  { cnf := [[0, 2], [1, 3], [2, 5, 6], [3, 5, 7], [4, 6, 7]], need := 10, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := some ({ cid := 18, perm := some [0, 0, 2, 1, 3, 4, 6, 5] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 18, perm := some [0, 0, 2, 1, 3, 4, 6, 5] })), fo2CtrlTrue := none },
      { var := 1, ctrlFalse := none, ctrlTrue := some ({ cid := 18, perm := some [0, 1, 1, 2, 3, 4, 5, 6] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 18, perm := some [0, 1, 1, 2, 3, 4, 5, 6] })), fo2CtrlTrue := none },
      { var := 2, ctrlFalse := some ({ cid := 20, perm := some [0, 1, 2, 2, 5, 3, 4, 6] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 20, perm := some [0, 1, 2, 2, 5, 3, 4, 6] })) },
      { var := 3, ctrlFalse := some ({ cid := 20, perm := some [1, 0, 2, 3, 5, 3, 6, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 20, perm := some [1, 0, 2, 3, 5, 3, 6, 4] })) },
      { var := 4, ctrlFalse := some ({ cid := 21, perm := some [0, 1, 2, 3, 4, 6, 4, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 21, perm := some [0, 1, 2, 3, 4, 6, 4, 5] })) },
      { var := 5, ctrlFalse := some ({ cid := 25, perm := some [0, 1, 2, 3, 6, 5, 4, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 25, perm := some [0, 1, 2, 3, 6, 5, 4, 5] })) },
      { var := 6, ctrlFalse := some ({ cid := 28, perm := some [0, 1, 3, 4, 2, 6, 6, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 28, perm := some [0, 1, 3, 4, 2, 6, 6, 5] })) },
      { var := 7, ctrlFalse := some ({ cid := 28, perm := some [1, 0, 4, 3, 2, 6, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 28, perm := some [1, 0, 4, 3, 2, 6, 5] })) }
    ] },
  { cnf := [[0, 2], [1, 3], [2, 5, 6], [4, 5, 7], [3, 6, 7, 8]], need := 11, rule := .pin1 8 false ({ cid := 29, perm := some [0, 1, 2, 3, 4, 6, 5, 7] }) },
  { cnf := [[0, 1], [0, 2], [1, 2, 3, 4]], need := 6, rule := .pin1 3 false ({ cid := 8, perm := some [0, 1, 2, 3, 3] }) },
  { cnf := [[0, 2], [1, 3], [1, 4], [2, 3, 4, 5]], need := 7, rule := .pin1 0 true ({ cid := 31, perm := some [0, 0, 3, 1, 2, 4] }) },
  { cnf := [[0, 2], [1, 3], [2, 3, 4, 5]], need := 6, rule := .pin1 4 false ({ cid := 26, perm := some [0, 1, 2, 3, 4, 4] }) },
  { cnf := [[0], [1], [2, 3], [4, 5]], need := 5, rule := .ess [0, 1, 2, 3, 4, 5] },
  { cnf := [[0, 2], [1, 3], [1, 4], [2, 3, 4]], need := 6, rule := .pin1 0 true ({ cid := 8, perm := some [0, 0, 3, 1, 2] }) },
  { cnf := [[0], [1, 3], [2, 4], [2, 5], [3, 4, 5]], need := 7, rule := .pin1 0 true ({ cid := 35, perm := some [0, 0, 1, 2, 3, 4] }) },
  { cnf := [[0], [1, 3], [2, 4], [3, 4, 5]], need := 6, rule := .noCherry [0, 1, 2, 3, 4, 5] },
  { cnf := [[0, 1], [2, 3], [4, 5]], need := 5, rule := .ess [0, 1, 2, 3, 4, 5] },
  { cnf := [[0, 3], [1, 4], [2, 5], [2, 6], [3, 4, 5, 6]], need := 9, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := some ({ cid := 32, perm := some [0, 0, 1, 5, 2, 3, 4] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 32, perm := some [0, 0, 1, 5, 2, 3, 4] })), fo2CtrlTrue := none },
      { var := 1, ctrlFalse := none, ctrlTrue := some ({ cid := 32, perm := some [0, 1, 1, 2, 5, 3, 4] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 32, perm := some [0, 1, 1, 2, 5, 3, 4] })), fo2CtrlTrue := none },
      { var := 2, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p4 ({ cid := 33, perm := some [0, 1, 2, 2, 3, 4, 5] }) ({ cid := 34, perm := some [2, 4, 2, 3, 5, 0, 1] })), fo2CtrlTrue := some (.p3 ({ cid := 33, perm := some [0, 1, 2, 2, 3, 4, 5] })) },
      { var := 3, ctrlFalse := some ({ cid := 36, perm := some [0, 1, 2, 3, 3, 4, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 36, perm := some [0, 1, 2, 3, 3, 4, 5] })) },
      { var := 4, ctrlFalse := some ({ cid := 36, perm := some [1, 0, 2, 3, 4, 4, 5] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 36, perm := some [1, 0, 2, 3, 4, 4, 5] })) },
      { var := 5, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 37, perm := some [1, 2, 0, 3, 4, 5, 5] })), fo2CtrlTrue := some (.p4 ({ cid := 37, perm := some [1, 2, 0, 3, 4, 5, 5] }) ({ cid := 38, perm := some [0, 2, 4, 1, 3, 5, 5] })) },
      { var := 6, ctrlFalse := none, ctrlTrue := none, fo2CtrlFalse := some (.p3 ({ cid := 37, perm := some [1, 2, 0, 3, 4, 5] })), fo2CtrlTrue := some (.p4 ({ cid := 37, perm := some [1, 2, 0, 3, 4, 5] }) ({ cid := 38, perm := some [0, 2, 4, 1, 3, 5] })) }
    ] },
  { cnf := [[0, 3], [1, 4], [2, 5], [2, 6, 7], [3, 4, 5, 7]], need := 10, rule := .pin1 6 false ({ cid := 39, perm := some [0, 1, 2, 3, 4, 5, 6, 6] }) },
  { cnf := [[0, 2], [1, 3], [4, 6, 7], [5, 6, 8], [2, 3, 7, 8]], need := 11, rule := .pin1 4 false ({ cid := 40, perm := some [0, 1, 3, 4, 4, 6, 2, 5, 7] }) },
  { cnf := [[0, 1], [2, 4, 6], [3, 5, 7], [4, 5, 8], [1, 6, 7, 8]], need := 11, rule := .pin1 0 true ({ cid := 14, perm := some [0, 7, 0, 1, 2, 3, 4, 5, 6] }) },
  { cnf := [[0, 1], [0, 2], [1, 3], [2, 3, 4]], need := 5, rule := .noCherry [0, 1, 2, 3, 4] },
  { cnf := [[1, 2], [0, 3], [1, 4], [2, 5], [3, 4, 5]], need := 7, rule := .split2 0 ({ cid := 22, perm := some [0, 3, 4, 0, 1, 2] }) ({ cid := 43, perm := some [0, 0, 1, 4, 2, 3] }) },
  { cnf := [[0, 1], [2, 4], [3, 5], [1, 2, 3], [4, 5, 6]], need := 9, rule := .split2 6 ({ cid := 44, perm := some [0, 3, 4, 5, 1, 2] }) ({ cid := 27, perm := some [0, 3, 4, 5, 1, 2] }) },
  { cnf := [[0, 1], [2, 3], [1, 2, 6], [3, 4, 7], [5, 6, 7]], need := 10, rule := .pin1 5 false ({ cid := 45, perm := some [0, 1, 2, 4, 6, 5, 3, 5] }) },
  { cnf := [[0, 1], [1, 5, 6], [2, 5, 7], [3, 6, 8], [4, 7, 8]], need := 11, rule := .pin1 2 false ({ cid := 46, perm := some [0, 1, 2, 5, 4, 2, 6, 3, 7] }) },
  { cnf := [[0, 1], [2, 4, 6], [3, 5, 7], [1, 4, 5, 9], [6, 7, 8, 9]], need := 13, rule := .firstGate [
      { var := 0, ctrlFalse := none, ctrlTrue := some ({ cid := 13, perm := some [0, 6, 0, 1, 2, 4, 3, 5, 7, 8] }), fo2CtrlFalse := some (.nctrl2 ({ cid := 13, perm := some [0, 6, 0, 1, 2, 4, 3, 5, 7, 8] })), fo2CtrlTrue := none },
      { var := 1, ctrlFalse := some ({ cid := 15, perm := some [0, 1, 1, 2, 3, 4, 5, 6, 8, 7] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 15, perm := some [0, 1, 1, 2, 3, 4, 5, 6, 8, 7] })) },
      { var := 2, ctrlFalse := some ({ cid := 16, perm := some [0, 1, 2, 4, 2, 5, 3, 6, 7, 8] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 16, perm := some [0, 1, 2, 4, 2, 5, 3, 6, 7, 8] })) },
      { var := 3, ctrlFalse := some ({ cid := 16, perm := some [0, 1, 4, 3, 5, 2, 6, 3, 7, 8] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 16, perm := some [0, 1, 4, 3, 5, 2, 6, 3, 7, 8] })) },
      { var := 4, ctrlFalse := some ({ cid := 30, perm := some [0, 2, 1, 4, 4, 5, 3, 7, 8, 6] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 30, perm := some [0, 2, 1, 4, 4, 5, 3, 7, 8, 6] })) },
      { var := 5, ctrlFalse := some ({ cid := 30, perm := some [0, 2, 4, 1, 5, 5, 7, 3, 8, 6] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 30, perm := some [0, 2, 4, 1, 5, 5, 7, 3, 8, 6] })) },
      { var := 6, ctrlFalse := some ({ cid := 41, perm := some [0, 2, 1, 4, 3, 7, 6, 6, 5, 8] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 41, perm := some [0, 2, 1, 4, 3, 7, 6, 6, 5, 8] })) },
      { var := 7, ctrlFalse := some ({ cid := 41, perm := some [0, 2, 4, 1, 7, 3, 6, 7, 5, 8] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 41, perm := some [0, 2, 4, 1, 7, 3, 6, 7, 5, 8] })) },
      { var := 8, ctrlFalse := some ({ cid := 42, perm := some [0, 1, 2, 3, 6, 7, 4, 5, 8, 8] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 42, perm := some [0, 1, 2, 3, 6, 7, 4, 5, 8, 8] })) },
      { var := 9, ctrlFalse := some ({ cid := 47, perm := some [0, 1, 2, 3, 5, 6, 7, 8, 4] }), ctrlTrue := none, fo2CtrlFalse := none, fo2CtrlTrue := some (.nctrl2 ({ cid := 47, perm := some [0, 1, 2, 3, 5, 6, 7, 8, 4] })) }
    ] },
  { cnf := [[0, 1], [2, 4, 6], [3, 5, 7], [4, 5, 8, 9], [1, 6, 7, 9, 10]], need := 14, rule := .pin1 10 false ({ cid := 48, perm := some [0, 1, 2, 3, 6, 7, 4, 5, 8, 9] }) }
  ]
  root := [[0, 1], [2, 4, 6], [3, 5, 7], [4, 5, 8, 9], [1, 6, 7, 9, 10]]
  target := 14

theorem admitted_dart_da5_phi : graph_dart_da5.phi = 14 := rfl

theorem admitted_dart_da5_lb : FcLB (protectedFn graph_dart_da5) 14 :=
  fcLB_of_relabel_equiv (perm := [10, 2, 8, 3, 0, 6, 4, 5, 7, 9, 1])
    (rfl : cnfEquiv (relabelCNF [10, 2, 8, 3, 0, 6, 4, 5, 7, 9, 1] (protectedCNF graph_dart_da5)) cert_dart_da5.root = true)
    (checkDagCert_sound (rfl : checkDagCert cert_dart_da5 = true))

theorem admitted_dart_da5_ub : MonUB (protectedFn graph_dart_da5) 14 :=
  protectedFn_monUB_of_matching (by decide) (isMatching_of_check (M := [0, 2]) rfl)

theorem admitted_dart_da5_exact : ExactComplexity (protectedFn graph_dart_da5) 14 :=
  exactComplexity_of_bounds admitted_dart_da5_lb admitted_dart_da5_ub

end Admitted_dart_da5
