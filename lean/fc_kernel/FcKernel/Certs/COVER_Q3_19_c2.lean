import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c1

namespace FcKernel.Certs

theorem s_COVER_Q3_19_500 : FcLB (evalCNF [[3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_84

theorem s_COVER_Q3_19_501 : FcLB (evalCNF [[3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_500

theorem s_COVER_Q3_19_502 : FcLB (evalCNF [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_500

theorem s_COVER_Q3_19_503 : FcLB (evalCNF [[3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_498

theorem s_COVER_Q3_19_504 : FcLB (evalCNF [[1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_154

theorem s_COVER_Q3_19_505 : FcLB (evalCNF [[3], [1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_504

theorem s_COVER_Q3_19_506 : FcLB (evalCNF [[3, 5], [5, 6], [10, 11], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_507 : FcLB (evalCNF [[2], [3, 5], [5, 6], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_506

theorem s_COVER_Q3_19_508 : FcLB (evalCNF [[2, 9], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_509 : FcLB (evalCNF [[3], [2, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_508

theorem s_COVER_Q3_19_510 : FcLB (evalCNF [[2, 9], [3, 5], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_509

theorem s_COVER_Q3_19_511 : FcLB (evalCNF [[1, 2], [2, 9], [10, 11], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_512 : FcLB (evalCNF [[5], [1, 2], [2, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_511

theorem s_COVER_Q3_19_513 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_334 s_COVER_Q3_19_197

theorem s_COVER_Q3_19_514 : FcLB (evalCNF [[1, 2], [2, 9], [10, 11], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_513

theorem s_COVER_Q3_19_515 : FcLB (evalCNF [[3, 5], [10, 11], [1, 5, 6], [6, 9, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_516 : FcLB (evalCNF [[3], [1, 2], [1, 6], [2, 9], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_513

theorem s_COVER_Q3_19_517 : FcLB (evalCNF [[3, 5], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_79

theorem s_COVER_Q3_19_518 : FcLB (evalCNF [[9], [3, 5], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_517

theorem s_COVER_Q3_19_519 : FcLB (evalCNF [[1], [9], [3, 5], [10, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_518

theorem s_COVER_Q3_19_520 : FcLB (evalCNF [[1, 2], [2, 9], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_521 : FcLB (evalCNF [[1, 2], [2, 9], [6, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_520

theorem s_COVER_Q3_19_522 : FcLB (evalCNF [[1, 2], [2, 9], [1, 5, 6], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_197 s_COVER_Q3_19_521

theorem s_COVER_Q3_19_523 : FcLB (evalCNF [[1, 2], [2, 9], [3, 5], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_522

theorem s_COVER_Q3_19_524 : FcLB (evalCNF [[5], [1, 2], [2, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_520

theorem s_COVER_Q3_19_525 : FcLB (evalCNF [[1, 2], [2, 9], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_526 : FcLB (evalCNF [[1, 2], [2, 9], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_524 s_COVER_Q3_19_525

theorem s_COVER_Q3_19_527 : FcLB (evalCNF [[10], [1, 2], [2, 9], [3, 5], [6, 9], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_526

theorem s_COVER_Q3_19_528 : FcLB (evalCNF [[3, 5], [6, 11], [10, 11], [1, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_529 : FcLB (evalCNF [[2], [3, 5], [6, 11], [10, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_528

theorem s_COVER_Q3_19_530 : FcLB (evalCNF [[1, 2], [3, 5], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_531 : FcLB (evalCNF [[10], [1, 2], [3, 5], [1, 5, 6]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_530

theorem s_COVER_Q3_19_532 : FcLB (evalCNF [[1, 2], [3, 5], [10, 11], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_531

theorem s_COVER_Q3_19_533 : FcLB (evalCNF [[1, 2], [2, 9], [3, 5], [1, 5, 6]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_534 : FcLB (evalCNF [[11], [1, 2], [2, 9], [3, 5], [1, 5, 6]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_533

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_535 : FcLB (evalCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]]) 10 :=
  have hn : isNormCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 1 false = [[2], [3, 5], [5, 6], [10, 11], [6, 9, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 1 true = [[2, 9], [3, 5], [10, 11], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 2 false = [[1], [9], [3, 5], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [9], [3, 5], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 2 true = [[3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 3 false = [[5], [1, 2], [2, 9], [10, 11], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [2, 9], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 3 true = [[1, 2], [2, 9], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [2, 9], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 5 false = [[3], [1, 2], [1, 6], [2, 9], [10, 11], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 2], [1, 6], [2, 9], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 5 true = [[1, 2], [2, 9], [10, 11], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 9], [10, 11], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 6 false = [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11], [10, 11]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 5], [9, 11], [10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 6 true = [[1, 2], [2, 9], [3, 5], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 9], [3, 5], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 9 false = [[2], [3, 5], [6, 11], [10, 11], [1, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[2], [3, 5], [6, 11], [10, 11], [1, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 9 true = [[1, 2], [3, 5], [10, 11], [1, 5, 6]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 5], [10, 11], [1, 5, 6]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 10 false = [[11], [1, 2], [2, 9], [3, 5], [1, 5, 6]] := rfl
  have hn0_10 : isNormCNF [[11], [1, 2], [2, 9], [3, 5], [1, 5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 10 true = [[1, 2], [2, 9], [3, 5], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [2, 9], [3, 5], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 11 false = [[10], [1, 2], [2, 9], [3, 5], [6, 9], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 2], [2, 9], [3, 5], [6, 9], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [2, 9], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] 11 true = [[1, 2], [2, 9], [3, 5], [1, 5, 6]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [2, 9], [3, 5], [1, 5, 6]] = true := rfl
  cnf_first_gate_ext (vs := [1, 2, 3, 5, 6, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_507)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_510))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_km13 (U := [(3, false), (5, true), (6, true), (10, false), (11, true)]) (R := [(5, true), (11, true)]) hn hn1_6 hr0_2 hr1_2 hr1_6 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401 rfl (le_of_ble rfl) s_COVER_Q3_19_515 rfl (le_of_ble rfl) s_COVER_Q3_19_519 rfl (forall_mem_cons (f1Mem_of_cnf (v := 3) (c := false) hn rfl hr1_3 rfl (le_of_ble rfl) s_COVER_Q3_19_514) (forall_mem_cons (f1Mem_of_cnf (v := 5) (c := true) hn rfl hr0_5 rfl (le_of_ble rfl) s_COVER_Q3_19_516) (forall_mem_cons (f1Mem_of_cnf (v := 6) (c := true) hn rfl hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_401) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := false) hn rfl hr1_10 rfl (le_of_ble rfl) s_COVER_Q3_19_523) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := true) hn rfl hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_527) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_104) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_534)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_523)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_527)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_527)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_515))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km4 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514)) (fg_ext_base (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_COVER_Q3_19_514))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_512)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_514))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_534)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_523))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_527)) (fg_ext_base (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_516))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_534)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_523))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_527)) (fg_ext_base (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_401))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_529)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_532))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_534)) (fg_ext_base (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_527)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_523)) (fg_ext_base (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_COVER_Q3_19_523))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_536 : FcLB (evalCNF [[1, 2], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_535

theorem s_COVER_Q3_19_537 : FcLB (evalCNF [[1, 2], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_504

theorem s_COVER_Q3_19_538 : FcLB (evalCNF [[3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_84

theorem s_COVER_Q3_19_539 : FcLB (evalCNF [[1, 2], [3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_538

theorem s_COVER_Q3_19_540 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_432

theorem s_COVER_Q3_19_541 : FcLB (evalCNF [[3, 4], [3, 5], [5, 6], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_21

theorem s_COVER_Q3_19_542 : FcLB (evalCNF [[2], [3, 4], [3, 5], [5, 6], [6, 11], [10, 11], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_541

theorem s_COVER_Q3_19_543 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_153

theorem s_COVER_Q3_19_544 : FcLB (evalCNF [[3], [1, 2], [1, 6], [2, 8], [6, 11], [10, 11], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_543

theorem s_COVER_Q3_19_545 : FcLB (evalCNF [[4, 10], [6, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_546 : FcLB (evalCNF [[3], [4, 10], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_545

theorem s_COVER_Q3_19_547 : FcLB (evalCNF [[3, 4], [3, 5], [4, 10], [6, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_546 s_COVER_Q3_19_5

theorem s_COVER_Q3_19_548 : FcLB (evalCNF [[3, 4], [3, 5], [6, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_547

theorem s_COVER_Q3_19_549 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_548

theorem s_COVER_Q3_19_550 : FcLB (evalCNF [[2, 8], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_551 : FcLB (evalCNF [[2], [10, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_552 : FcLB (evalCNF [[2, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_551

theorem s_COVER_Q3_19_553 : FcLB (evalCNF [[4], [2, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_552

theorem s_COVER_Q3_19_554 : FcLB (evalCNF [[2, 8], [3, 4], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_73 s_COVER_Q3_19_550 s_COVER_Q3_19_81 s_COVER_Q3_19_553 s_COVER_Q3_19_82

theorem s_COVER_Q3_19_555 : FcLB (evalCNF [[2, 8], [3, 4], [6, 11], [10, 11], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_554

theorem s_COVER_Q3_19_556 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [6, 11], [10, 11], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_555

theorem s_COVER_Q3_19_557 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]]) 12 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_542 s_COVER_Q3_19_544 s_COVER_Q3_19_549 s_COVER_Q3_19_556 s_COVER_Q3_19_555

theorem s_COVER_Q3_19_558 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [3, 5], [4, 8], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_456

theorem s_COVER_Q3_19_559 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_558

theorem s_COVER_Q3_19_560 : FcLB (evalCNF [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_559

theorem s_COVER_Q3_19_561 : FcLB (evalCNF [[3, 5], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_562 : FcLB (evalCNF [[1, 2], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_563 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_19_564 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_563

theorem s_COVER_Q3_19_565 : FcLB (evalCNF [[3], [6, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_564

theorem s_COVER_Q3_19_566 : FcLB (evalCNF [[3, 5], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_565

theorem s_COVER_Q3_19_567 : FcLB (evalCNF [[1], [3, 5], [6, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_566

theorem s_COVER_Q3_19_568 : FcLB (evalCNF [[1], [6, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_564

theorem s_COVER_Q3_19_569 : FcLB (evalCNF [[1, 2], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_568

theorem s_COVER_Q3_19_570 : FcLB (evalCNF [[5], [1, 2], [6, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_569

theorem s_COVER_Q3_19_571 : FcLB (evalCNF [[5], [6, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_564

theorem s_COVER_Q3_19_572 : FcLB (evalCNF [[1], [5], [6, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_571

theorem s_COVER_Q3_19_573 : FcLB (evalCNF [[1, 2], [3, 5], [6, 9], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_561 s_COVER_Q3_19_562 s_COVER_Q3_19_567 s_COVER_Q3_19_570 s_COVER_Q3_19_572

theorem s_COVER_Q3_19_574 : FcLB (evalCNF [[1, 2], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_526 s_COVER_Q3_19_573

theorem s_COVER_Q3_19_575 : FcLB (evalCNF [[1, 2], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_574

theorem s_COVER_Q3_19_576 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_575

theorem s_COVER_Q3_19_577 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_574

theorem s_COVER_Q3_19_578 : FcLB (evalCNF [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_577

theorem s_COVER_Q3_19_579 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_495

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_580 : FcLB (evalCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 1 false = [[2], [3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 1 true = [[3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 false = [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [3, 5], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 true = [[3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 false = [[4], [5], [1, 2], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [5], [1, 2], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 true = [[1, 2], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 false = [[3], [1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [8, 10], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 true = [[1, 2], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 false = [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [1, 2], [1, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 true = [[1, 2], [3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 false = [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [3, 4], [3, 5], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 true = [[1, 2], [3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 false = [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 true = [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 false = [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 true = [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 false = [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 true = [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 false = [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 true = [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [3, 4], [3, 5], [1, 5, 6], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_499) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_501)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_502) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_503)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_576) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_579) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_537)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_505) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_536)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_212) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_539)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_433) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_579)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_579)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_576)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_579)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_576) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_576)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_581 : FcLB (evalCNF [[2], [3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_23

theorem s_COVER_Q3_19_582 : FcLB (evalCNF [[9], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_369

theorem s_COVER_Q3_19_583 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_582 s_COVER_Q3_19_351

theorem s_COVER_Q3_19_584 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_583

theorem s_COVER_Q3_19_585 : FcLB (evalCNF [[4], [1, 2], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_112

theorem s_COVER_Q3_19_586 : FcLB (evalCNF [[10], [1, 2], [2, 9], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_522

theorem s_COVER_Q3_19_587 : FcLB (evalCNF [[1, 2], [2, 9], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_586 s_COVER_Q3_19_514

theorem s_COVER_Q3_19_588 : FcLB (evalCNF [[1, 2], [2, 9], [4, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_587

theorem s_COVER_Q3_19_589 : FcLB (evalCNF [[3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_23

theorem s_COVER_Q3_19_590 : FcLB (evalCNF [[1, 2], [2, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_112

theorem s_COVER_Q3_19_591 : FcLB (evalCNF [[5, 6], [5, 7], [6, 11], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_592 : FcLB (evalCNF [[5, 6], [5, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_593 : FcLB (evalCNF [[5, 6], [5, 7], [7, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_592

theorem s_COVER_Q3_19_594 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_591 s_COVER_Q3_19_593

theorem s_COVER_Q3_19_595 : FcLB (evalCNF [[5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_594

theorem s_COVER_Q3_19_596 : FcLB (evalCNF [[1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_595

theorem s_COVER_Q3_19_597 : FcLB (evalCNF [[1], [9], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_582

theorem s_COVER_Q3_19_598 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_404

theorem s_COVER_Q3_19_599 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_598

theorem s_COVER_Q3_19_600 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_599

theorem s_COVER_Q3_19_601 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [6, 11], [3, 5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_21

theorem s_COVER_Q3_19_602 : FcLB (evalCNF [[3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_601

theorem s_COVER_Q3_19_603 : FcLB (evalCNF [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_602

theorem s_COVER_Q3_19_604 : FcLB (evalCNF [[1], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_369

theorem s_COVER_Q3_19_605 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_604 s_COVER_Q3_19_370

theorem s_COVER_Q3_19_606 : FcLB (evalCNF [[1, 2], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_605

theorem s_COVER_Q3_19_607 : FcLB (evalCNF [[1, 2], [2, 9], [5, 7], [7, 11], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_110

theorem s_COVER_Q3_19_608 : FcLB (evalCNF [[1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_607

theorem s_COVER_Q3_19_609 : FcLB (evalCNF [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_608

theorem s_COVER_Q3_19_610 : FcLB (evalCNF [[3], [1, 2], [2, 9], [1, 5, 6], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_522

theorem s_COVER_Q3_19_611 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [3, 5], [1, 5, 6], [6, 9, 11]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_610 s_COVER_Q3_19_523

theorem s_COVER_Q3_19_612 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_611

theorem s_COVER_Q3_19_613 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [7, 10], [3, 5, 7]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_371 s_COVER_Q3_19_372

theorem s_COVER_Q3_19_614 : FcLB (evalCNF [[3, 4], [4, 10], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_613

theorem s_COVER_Q3_19_615 : FcLB (evalCNF [[2], [3, 4], [4, 10], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_614

theorem s_COVER_Q3_19_616 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_373

theorem s_COVER_Q3_19_617 : FcLB (evalCNF [[9], [1, 2], [1, 5], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_616

theorem s_COVER_Q3_19_618 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_619 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_620 : FcLB (evalCNF [[2], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_372

theorem s_COVER_Q3_19_621 : FcLB (evalCNF [[2, 9], [3, 4], [4, 10], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_620

theorem s_COVER_Q3_19_622 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_615 s_COVER_Q3_19_617 s_COVER_Q3_19_618 s_COVER_Q3_19_619 s_COVER_Q3_19_621

theorem s_COVER_Q3_19_623 : FcLB (evalCNF [[2], [3, 4], [3, 7], [4, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_217

theorem s_COVER_Q3_19_624 : FcLB (evalCNF [[2, 9], [3, 4], [3, 7], [4, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_623

theorem s_COVER_Q3_19_625 : FcLB (evalCNF [[1], [2, 9], [3, 4], [3, 7], [4, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_624

theorem s_COVER_Q3_19_626 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [3, 7], [4, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_627 : FcLB (evalCNF [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_625 s_COVER_Q3_19_626

theorem s_COVER_Q3_19_628 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_627

theorem s_COVER_Q3_19_629 : FcLB (evalCNF [[3], [10], [1, 2], [2, 9], [1, 5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_586

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_630 : FcLB (evalCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 1 false = [[2], [3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 1 true = [[2, 9], [3, 4], [4, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[1], [9], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [9], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[4], [1, 2], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [2, 9], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[1, 2], [2, 9], [4, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [2, 9], [4, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 4 false = [[3], [10], [1, 2], [2, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [10], [1, 2], [2, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 4 true = [[1, 2], [2, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 9], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [2, 9], [3, 4], [3, 7], [4, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[1, 2], [1, 5], [2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [2, 9], [3, 4], [4, 10], [9, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[1, 2], [2, 9], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[1, 2], [2, 9], [3, 4], [3, 5], [4, 10], [10, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[1, 2], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[1, 2], [2, 9], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [2, 9], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_581)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_584))) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_km10_s0 hn hn0_2 hn0_4 hn1_2 hr0_2 hr1_2 hr0_4 hr1_4 rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589 rfl (le_of_ble rfl) s_COVER_Q3_19_590 rfl (le_of_ble rfl) s_COVER_Q3_19_596 rfl (le_of_ble rfl) s_COVER_Q3_19_597) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km6 hn hn0_2 hr0_2 hr1_5 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_600 rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_6 rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_km11 hn hn1_6 hn1_2 hr0_2 hr1_2 hr1_6 hr0_6 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434 rfl (le_of_ble rfl) s_COVER_Q3_19_589 rfl (le_of_ble rfl) s_COVER_Q3_19_597 rfl (le_of_ble rfl) s_COVER_Q3_19_382) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km6 hn hn0_2 hr0_2 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_628 rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_589))) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_585)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_588))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km6 hn hn0_4 hr0_4 hr1_5 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_600 rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km4 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_km11 hn hn1_7 hn1_4 hr0_4 hr1_4 hr1_7 hr0_7 rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540 rfl (le_of_ble rfl) s_COVER_Q3_19_590 rfl (le_of_ble rfl) s_COVER_Q3_19_629 rfl (le_of_ble rfl) s_COVER_Q3_19_535) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km6 hn hn0_4 hr0_4 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_628 rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_590))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km4 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km4 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_229)) (fg_ext_base (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km5 hn hn1_11 hr1_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_600 rfl (le_of_ble rfl) s_COVER_Q3_19_229))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434)) (fg_ext_base (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_434))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540)) (fg_ext_base (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622)) (fg_ext_base (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_540))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_606))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_612))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_631 : FcLB (evalCNF [[3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_541

theorem s_COVER_Q3_19_632 : FcLB (evalCNF [[2], [3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_631

theorem s_COVER_Q3_19_633 : FcLB (evalCNF [[2, 8], [3, 4], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_302

theorem s_COVER_Q3_19_634 : FcLB (evalCNF [[1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_129

theorem s_COVER_Q3_19_635 : FcLB (evalCNF [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_634

theorem s_COVER_Q3_19_636 : FcLB (evalCNF [[1, 2], [1, 6], [2, 8], [6, 11], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_153

theorem s_COVER_Q3_19_637 : FcLB (evalCNF [[1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_636

theorem s_COVER_Q3_19_638 : FcLB (evalCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_637

theorem s_COVER_Q3_19_639 : FcLB (evalCNF [[3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_631

theorem s_COVER_Q3_19_640 : FcLB (evalCNF [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_637

theorem s_COVER_Q3_19_641 : FcLB (evalCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_634

theorem s_COVER_Q3_19_642 : FcLB (evalCNF [[3, 4], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_643 : FcLB (evalCNF [[2, 8], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_644 : FcLB (evalCNF [[8], [3, 4], [7, 10]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_465

theorem s_COVER_Q3_19_645 : FcLB (evalCNF [[2], [7, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_646 : FcLB (evalCNF [[2, 8], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_645

theorem s_COVER_Q3_19_647 : FcLB (evalCNF [[4], [2, 8], [7, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_646

theorem s_COVER_Q3_19_648 : FcLB (evalCNF [[8], [7, 10]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_649 : FcLB (evalCNF [[4], [8], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_648

theorem s_COVER_Q3_19_650 : FcLB (evalCNF [[2, 8], [3, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_642 s_COVER_Q3_19_643 s_COVER_Q3_19_644 s_COVER_Q3_19_647 s_COVER_Q3_19_649

theorem s_COVER_Q3_19_651 : FcLB (evalCNF [[2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_300 s_COVER_Q3_19_650

theorem s_COVER_Q3_19_652 : FcLB (evalCNF [[2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_651

theorem s_COVER_Q3_19_653 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_652

theorem s_COVER_Q3_19_654 : FcLB (evalCNF [[4], [1, 2], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_129

theorem s_COVER_Q3_19_655 : FcLB (evalCNF [[1, 2], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_654

theorem s_COVER_Q3_19_656 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_276

theorem s_COVER_Q3_19_657 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_651

theorem s_COVER_Q3_19_658 : FcLB (evalCNF [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_657

theorem s_COVER_Q3_19_659 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_458

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_660 : FcLB (evalCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 false = [[2], [3, 4], [5, 6], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 1 true = [[2, 8], [3, 4], [6, 11], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 false = [[1], [8], [3, 4], [6, 11], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [8], [3, 4], [6, 11], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 2 true = [[3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 false = [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [2, 8], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 3 true = [[1, 2], [2, 8], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 false = [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [2, 8], [6, 11], [8, 10], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 4 true = [[1, 2], [2, 8], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [2, 8], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 false = [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [2, 8], [3, 4], [3, 7], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 5 true = [[1, 2], [2, 8], [3, 4], [6, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 6 false = [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [1, 2], [1, 5], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 6 true = [[1, 2], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 false = [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_7 : isNormCNF [[1, 2], [2, 8], [3, 4], [3, 5], [6, 11], [10, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 7 true = [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 false = [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [3, 4], [4, 10], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 8 true = [[1, 2], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 false = [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 10 true = [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 false = [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] 11 true = [[1, 2], [2, 8], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [2, 8], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_632) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_633)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km4 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km4 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_658) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_659) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_639)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_635) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_638)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_640) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_641)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_277) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_658) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_659)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_459) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_653)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_557) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_658) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_659)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_603) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_658) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_659)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_661 : FcLB (evalCNF [[3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_40

theorem s_COVER_Q3_19_662 : FcLB (evalCNF [[2], [3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_661

theorem s_COVER_Q3_19_663 : FcLB (evalCNF [[3, 4], [3, 7], [4, 8], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_65

theorem s_COVER_Q3_19_664 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_663

theorem s_COVER_Q3_19_665 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_664

theorem s_COVER_Q3_19_666 : FcLB (evalCNF [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_664

theorem s_COVER_Q3_19_667 : FcLB (evalCNF [[3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_661

theorem s_COVER_Q3_19_668 : FcLB (evalCNF [[1, 2], [1, 5], [5, 7], [7, 11], [9, 11], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_110

theorem s_COVER_Q3_19_669 : FcLB (evalCNF [[1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_668

theorem s_COVER_Q3_19_670 : FcLB (evalCNF [[4], [1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_669

theorem s_COVER_Q3_19_671 : FcLB (evalCNF [[1, 2], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_345

theorem s_COVER_Q3_19_672 : FcLB (evalCNF [[1, 2], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_669

theorem s_COVER_Q3_19_673 : FcLB (evalCNF [[4, 8], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_674 : FcLB (evalCNF [[1, 2], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_675 : FcLB (evalCNF [[4], [6, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_564

theorem s_COVER_Q3_19_676 : FcLB (evalCNF [[4, 8], [6, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_675

theorem s_COVER_Q3_19_677 : FcLB (evalCNF [[2], [4, 8], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_676

theorem s_COVER_Q3_19_678 : FcLB (evalCNF [[8], [1, 2], [6, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_569

theorem s_COVER_Q3_19_679 : FcLB (evalCNF [[8], [6, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_564

theorem s_COVER_Q3_19_680 : FcLB (evalCNF [[2], [8], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_679

theorem s_COVER_Q3_19_681 : FcLB (evalCNF [[1, 2], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_673 s_COVER_Q3_19_674 s_COVER_Q3_19_677 s_COVER_Q3_19_678 s_COVER_Q3_19_680

theorem s_COVER_Q3_19_682 : FcLB (evalCNF [[1, 2], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_343 s_COVER_Q3_19_681

theorem s_COVER_Q3_19_683 : FcLB (evalCNF [[1, 2], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_682

theorem s_COVER_Q3_19_684 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_683

theorem s_COVER_Q3_19_685 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_40

theorem s_COVER_Q3_19_686 : FcLB (evalCNF [[1, 2], [3, 4], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_685

theorem s_COVER_Q3_19_687 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_682

theorem s_COVER_Q3_19_688 : FcLB (evalCNF [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_687

theorem s_COVER_Q3_19_689 : FcLB (evalCNF [[1, 2], [1, 5], [3, 4], [4, 8], [2, 8, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_558

theorem s_COVER_Q3_19_690 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_689

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_691 : FcLB (evalCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 1 false = [[2], [3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 1 true = [[3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 false = [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [4, 8], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 true = [[3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 false = [[4], [1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [5, 7], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 true = [[1, 2], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 false = [[3], [8], [1, 2], [7, 11], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [8], [1, 2], [7, 11], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 true = [[1, 2], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 false = [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 true = [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 false = [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [1, 5], [3, 4], [4, 8], [7, 11], [9, 11], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 true = [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 false = [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [1, 2], [3, 4], [3, 5], [4, 8], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 true = [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 false = [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 2], [2, 9], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 true = [[1, 2], [3, 4], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [7, 11], [1, 5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 false = [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[1, 2], [2, 8], [3, 4], [4, 8], [6, 11], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 true = [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 false = [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 true = [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [3, 4], [4, 8], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_662) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_665)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_666) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_667)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_670) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_671)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km4 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km4 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km4 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_688) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_690) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_672)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_303) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_688) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_690)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_492) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_688) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_690)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_560) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_684)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_609) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_686)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_656) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_688) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_690)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_692 : FcLB (evalCNF [[5, 6], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_693 : FcLB (evalCNF [[5, 6], [7, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_470

theorem s_COVER_Q3_19_694 : FcLB (evalCNF [[3], [5, 6], [7, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_693

theorem s_COVER_Q3_19_695 : FcLB (evalCNF [[3, 4], [5, 6], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_692 s_COVER_Q3_19_460 s_COVER_Q3_19_694 s_COVER_Q3_19_466 s_COVER_Q3_19_471

theorem s_COVER_Q3_19_696 : FcLB (evalCNF [[3, 4], [5, 6], [7, 10], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_613 s_COVER_Q3_19_695

theorem s_COVER_Q3_19_697 : FcLB (evalCNF [[3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_696

theorem s_COVER_Q3_19_698 : FcLB (evalCNF [[2], [3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_697

theorem s_COVER_Q3_19_699 : FcLB (evalCNF [[7, 10], [8, 9], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_700 : FcLB (evalCNF [[3, 4], [8, 9], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_701 : FcLB (evalCNF [[7, 10], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_648

theorem s_COVER_Q3_19_702 : FcLB (evalCNF [[4], [7, 10], [8, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_701

theorem s_COVER_Q3_19_703 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_Q3_19_704 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_703

theorem s_COVER_Q3_19_705 : FcLB (evalCNF [[3], [8, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_704

theorem s_COVER_Q3_19_706 : FcLB (evalCNF [[3, 4], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_705

theorem s_COVER_Q3_19_707 : FcLB (evalCNF [[10], [3, 4], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_706

theorem s_COVER_Q3_19_708 : FcLB (evalCNF [[10], [8, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_704

theorem s_COVER_Q3_19_709 : FcLB (evalCNF [[4], [10], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_708

theorem s_COVER_Q3_19_710 : FcLB (evalCNF [[3, 4], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_699 s_COVER_Q3_19_700 s_COVER_Q3_19_702 s_COVER_Q3_19_707 s_COVER_Q3_19_709

theorem s_COVER_Q3_19_711 : FcLB (evalCNF [[3, 4], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_304 s_COVER_Q3_19_710

theorem s_COVER_Q3_19_712 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_711

theorem s_COVER_Q3_19_713 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_712

theorem s_COVER_Q3_19_714 : FcLB (evalCNF [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_712

theorem s_COVER_Q3_19_715 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_697

theorem s_COVER_Q3_19_716 : FcLB (evalCNF [[1, 2], [2, 9], [5, 7], [6, 9], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_524 s_COVER_Q3_19_525

theorem s_COVER_Q3_19_717 : FcLB (evalCNF [[5, 7], [6, 9], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_718 : FcLB (evalCNF [[5, 7], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_571

theorem s_COVER_Q3_19_719 : FcLB (evalCNF [[1], [5, 7], [6, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_718

theorem s_COVER_Q3_19_720 : FcLB (evalCNF [[1, 2], [5, 7], [6, 9], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_717 s_COVER_Q3_19_562 s_COVER_Q3_19_719 s_COVER_Q3_19_570 s_COVER_Q3_19_572

theorem s_COVER_Q3_19_721 : FcLB (evalCNF [[1, 2], [5, 7], [6, 9], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_716 s_COVER_Q3_19_720

theorem s_COVER_Q3_19_722 : FcLB (evalCNF [[1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_721

theorem s_COVER_Q3_19_723 : FcLB (evalCNF [[4], [1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_722

theorem s_COVER_Q3_19_724 : FcLB (evalCNF [[1, 2], [1, 6], [6, 9], [8, 10], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_341 s_COVER_Q3_19_342

theorem s_COVER_Q3_19_725 : FcLB (evalCNF [[6, 9], [8, 10], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_726 : FcLB (evalCNF [[1, 2], [8, 10], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_727 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_Q3_19_728 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_727

theorem s_COVER_Q3_19_729 : FcLB (evalCNF [[6], [8, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_728

theorem s_COVER_Q3_19_730 : FcLB (evalCNF [[6, 9], [8, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_729

theorem s_COVER_Q3_19_731 : FcLB (evalCNF [[2], [6, 9], [8, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_730

theorem s_COVER_Q3_19_732 : FcLB (evalCNF [[1], [8, 10]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_728

theorem s_COVER_Q3_19_733 : FcLB (evalCNF [[1, 2], [8, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_732

theorem s_COVER_Q3_19_734 : FcLB (evalCNF [[9], [1, 2], [8, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_733

theorem s_COVER_Q3_19_735 : FcLB (evalCNF [[9], [8, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_728

theorem s_COVER_Q3_19_736 : FcLB (evalCNF [[2], [9], [8, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_735

theorem s_COVER_Q3_19_737 : FcLB (evalCNF [[1, 2], [6, 9], [8, 10], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_725 s_COVER_Q3_19_726 s_COVER_Q3_19_731 s_COVER_Q3_19_734 s_COVER_Q3_19_736

theorem s_COVER_Q3_19_738 : FcLB (evalCNF [[1, 2], [6, 9], [8, 10], [1, 5, 6], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_724 s_COVER_Q3_19_737

theorem s_COVER_Q3_19_739 : FcLB (evalCNF [[1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_738

theorem s_COVER_Q3_19_740 : FcLB (evalCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_739

theorem s_COVER_Q3_19_741 : FcLB (evalCNF [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_739

theorem s_COVER_Q3_19_742 : FcLB (evalCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_722

theorem s_COVER_Q3_19_743 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_710

theorem s_COVER_Q3_19_744 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_743

theorem s_COVER_Q3_19_745 : FcLB (evalCNF [[3, 4], [7, 10], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_650

theorem s_COVER_Q3_19_746 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_745

theorem s_COVER_Q3_19_747 : FcLB (evalCNF [[6], [3, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_642

theorem s_COVER_Q3_19_748 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_747

theorem s_COVER_Q3_19_749 : FcLB (evalCNF [[2], [3, 4], [6, 9], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_748

end FcKernel.Certs
