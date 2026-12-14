import FcKernel.DagDescent
import FcKernel.Certs.COVER_Q3_19_c0
import FcKernel.Certs.COVER_Q3_19_c1
import FcKernel.Certs.COVER_Q3_19_c2

namespace FcKernel.Certs

theorem s_COVER_Q3_19_750 : FcLB (evalCNF [[1], [3, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_642

theorem s_COVER_Q3_19_751 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_750

theorem s_COVER_Q3_19_752 : FcLB (evalCNF [[9], [1, 2], [3, 4], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_751

theorem s_COVER_Q3_19_753 : FcLB (evalCNF [[9], [3, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_642

theorem s_COVER_Q3_19_754 : FcLB (evalCNF [[2], [9], [3, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_753

theorem s_COVER_Q3_19_755 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_744 s_COVER_Q3_19_746 s_COVER_Q3_19_749 s_COVER_Q3_19_752 s_COVER_Q3_19_754

theorem s_COVER_Q3_19_756 : FcLB (evalCNF [[3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_651

theorem s_COVER_Q3_19_757 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_756

theorem s_COVER_Q3_19_758 : FcLB (evalCNF [[1, 2], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_682

theorem s_COVER_Q3_19_759 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_758

theorem s_COVER_Q3_19_760 : FcLB (evalCNF [[3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_695

theorem s_COVER_Q3_19_761 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_760

theorem s_COVER_Q3_19_762 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_695

theorem s_COVER_Q3_19_763 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_762

theorem s_COVER_Q3_19_764 : FcLB (evalCNF [[6], [3, 4], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_460

theorem s_COVER_Q3_19_765 : FcLB (evalCNF [[3, 4], [6, 9], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_764

theorem s_COVER_Q3_19_766 : FcLB (evalCNF [[1], [3, 4], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_765

theorem s_COVER_Q3_19_767 : FcLB (evalCNF [[1], [3, 4], [7, 10], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_460

theorem s_COVER_Q3_19_768 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_767

theorem s_COVER_Q3_19_769 : FcLB (evalCNF [[6], [1, 2], [3, 4], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_768

theorem s_COVER_Q3_19_770 : FcLB (evalCNF [[1], [6], [3, 4], [7, 10], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_764

theorem s_COVER_Q3_19_771 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_761 s_COVER_Q3_19_763 s_COVER_Q3_19_766 s_COVER_Q3_19_769 s_COVER_Q3_19_770

theorem s_COVER_Q3_19_772 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 10], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_696

theorem s_COVER_Q3_19_773 : FcLB (evalCNF [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_772

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_774 : FcLB (evalCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 1 false = [[2], [3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 1 true = [[3, 4], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 false = [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 4], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 true = [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 false = [[4], [1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [1, 2], [5, 7], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 true = [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 false = [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [1, 2], [6, 9], [7, 10], [8, 10], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 true = [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 false = [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 true = [[1, 2], [3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 false = [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[9], [1, 2], [1, 5], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 true = [[1, 2], [3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 4], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 false = [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [1, 2], [3, 4], [3, 5], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 true = [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 false = [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 true = [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 false = [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [1, 2], [2, 8], [3, 4], [7, 10], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 true = [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 4], [7, 10], [1, 5, 6], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 false = [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [1, 2], [3, 4], [4, 8], [6, 9], [1, 5, 6], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 true = [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[1, 2], [3, 4], [6, 9], [1, 5, 6], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_698) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_713)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_714) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_715)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_723) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_740)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_741) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_742)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_313) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_755)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_494) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_757)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_759) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_759)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_759) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_759)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_578) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_759) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_759)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_771) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_622) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_771) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_771)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_658) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_658) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_773) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_773)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem s_COVER_Q3_19_775_hn : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_1 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hr1_1 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hr0_2 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 false = [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_2 : isNormCNF [[1], [3, 4], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_2 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 true = [[3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_2 : isNormCNF [[3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_3 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[4], [1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_3 : isNormCNF [[4], [1, 2], [5, 7], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_3 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_3 : isNormCNF [[1, 2], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_4 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_4 : isNormCNF [[3], [1, 2], [8, 10], [1, 5, 6], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_4 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_4 : isNormCNF [[1, 2], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_5 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_5 : isNormCNF [[1, 2], [1, 6], [3, 4], [3, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_5 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[1, 2], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_5 : isNormCNF [[1, 2], [3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_6 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_6 : isNormCNF [[1, 2], [1, 5], [3, 4], [9, 11], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_6 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[1, 2], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_6 : isNormCNF [[1, 2], [3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_7 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_7 : isNormCNF [[1, 2], [3, 4], [3, 5], [10, 11], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_7 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_7 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_8 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_8 : isNormCNF [[1, 2], [2, 9], [3, 4], [4, 10], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_8 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_8 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_9 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_9 : isNormCNF [[1, 2], [2, 8], [3, 4], [6, 11], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_9 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_9 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_10 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn0_10 : isNormCNF [[1, 2], [3, 4], [4, 8], [7, 11], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_10 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
private theorem s_COVER_Q3_19_775_hn1_10 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
private theorem s_COVER_Q3_19_775_hr0_11 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
private theorem s_COVER_Q3_19_775_hn0_11 : isNormCNF [[1, 2], [3, 4], [6, 9], [7, 10], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
private theorem s_COVER_Q3_19_775_hr1_11 : restrictCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
private theorem s_COVER_Q3_19_775_hn1_11 : isNormCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_0 : ∀ y ∈ ([2, 3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 1 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_2 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_2 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_2 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_2 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_3 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_3 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_3 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_3 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_4 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_4 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_4 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_4 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_1 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_43) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr1_1 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_87)) forall_mem_nil))))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_1 : ∀ y ∈ ([3, 4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 2 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_3 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_3 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_3 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_3 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_4 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_4 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_4 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_4 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_2 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_88) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr1_2 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_89)) forall_mem_nil)))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_2 : ∀ y ∈ ([4, 5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 3 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_4 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_4 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_4 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_4 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_3 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_132) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr1_3 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_175)) forall_mem_nil))))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_3 : ∀ y ∈ ([5, 6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 4 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_5 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_4 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_176) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr1_4 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_177)) forall_mem_nil)))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_4 : ∀ y ∈ ([6, 7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 5 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_6 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_5 s_COVER_Q3_19_775_hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_5 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_5 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_5 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_5 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_5 s_COVER_Q3_19_775_hr1_5 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_774) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_5 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_346)) forall_mem_nil))))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_5 : ∀ y ∈ ([7, 8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 6 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_7 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_6 s_COVER_Q3_19_775_hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_6 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_6 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_6 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_6 s_COVER_Q3_19_775_hr1_6 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_774) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_6 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_497)) forall_mem_nil)))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_6 : ∀ y ∈ ([8, 9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 7 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_8 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_7 s_COVER_Q3_19_775_hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_7 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_7 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_7 s_COVER_Q3_19_775_hr1_7 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_774) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_7 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_580)) forall_mem_nil))))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_7 : ∀ y ∈ ([9, 10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 8 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_9 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_8 s_COVER_Q3_19_775_hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_8 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_8 s_COVER_Q3_19_775_hr1_8 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_774) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_8 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_630)) forall_mem_nil)))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_8 : ∀ y ∈ ([10, 11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 9 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_10 s_COVER_Q3_19_775_hr0_9 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_9 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr1_9 s_COVER_Q3_19_775_hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr0_9 s_COVER_Q3_19_775_hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_9 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_9 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_9 s_COVER_Q3_19_775_hr1_9 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_774) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_9 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_660)) forall_mem_nil))
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_9 : ∀ y ∈ ([11] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 10 y a b :=
  (forall_mem_cons (forall_bool2 (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn0_11 s_COVER_Q3_19_775_hr0_10 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km1_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_10 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691) (fg_km2_d2 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_10 s_COVER_Q3_19_775_hr1_10 s_COVER_Q3_19_775_hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_774) (fg_km3 s_COVER_Q3_19_775_hn s_COVER_Q3_19_775_hn1_11 s_COVER_Q3_19_775_hr0_10 s_COVER_Q3_19_775_hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_691)) forall_mem_nil)
set_option maxHeartbeats 4000000 in
private theorem s_COVER_Q3_19_775_row_10 : ∀ y ∈ ([] : List Nat), ∀ a b : Bool, FirstGateKill (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 11 y a b :=
  forall_mem_nil
theorem s_COVER_Q3_19_775 : FcLB (evalCNF [[1, 2], [3, 4], [1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 :=
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) s_COVER_Q3_19_775_hn rfl (le_of_ble rfl) ⟨s_COVER_Q3_19_775_row_0, ⟨s_COVER_Q3_19_775_row_1, ⟨s_COVER_Q3_19_775_row_2, ⟨s_COVER_Q3_19_775_row_3, ⟨s_COVER_Q3_19_775_row_4, ⟨s_COVER_Q3_19_775_row_5, ⟨s_COVER_Q3_19_775_row_6, ⟨s_COVER_Q3_19_775_row_7, ⟨s_COVER_Q3_19_775_row_8, ⟨s_COVER_Q3_19_775_row_9, ⟨s_COVER_Q3_19_775_row_10, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_776 : FcLB (evalCNF [[8, 9], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_777 : FcLB (evalCNF [[7], [8, 9], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_776

theorem s_COVER_Q3_19_778 : FcLB (evalCNF [[6], [7], [8, 9], [8, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_777

theorem s_COVER_Q3_19_779 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_780 : FcLB (evalCNF [[5, 7], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_781 : FcLB (evalCNF [[5, 6], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_782 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_783 : FcLB (evalCNF [[5, 6], [5, 7], [7, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_784 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_785 : FcLB (evalCNF [[7, 10], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_786 : FcLB (evalCNF [[9], [7, 10], [8, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_785

theorem s_COVER_Q3_19_787 : FcLB (evalCNF [[5], [9], [7, 10], [8, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_786

theorem s_COVER_Q3_19_788 : FcLB (evalCNF [[6, 9], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_789 : FcLB (evalCNF [[10], [6, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_788

theorem s_COVER_Q3_19_790 : FcLB (evalCNF [[5], [10], [6, 9], [8, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_789

theorem s_COVER_Q3_19_791 : FcLB (evalCNF [[5, 6], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_792 : FcLB (evalCNF [[10], [5, 6], [5, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_791

theorem s_COVER_Q3_19_793 : FcLB (evalCNF [[9], [10], [5, 6], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_792

theorem s_COVER_Q3_19_794 : FcLB (evalCNF [[5, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_795 : FcLB (evalCNF [[8], [5, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_794

theorem s_COVER_Q3_19_796 : FcLB (evalCNF [[6], [8], [5, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_795

theorem s_COVER_Q3_19_797 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  have hn : isNormCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 5 false = [[6], [7], [8, 9], [8, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [7], [8, 9], [8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 5 true = [[6, 9], [7, 10], [8, 9], [8, 10]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 false = [[5], [9], [7, 10], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [7, 10], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 6 true = [[5, 7], [7, 10], [8, 9], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[5, 7], [7, 10], [8, 9], [8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 false = [[5], [10], [6, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [6, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 7 true = [[5, 6], [6, 9], [8, 9], [8, 10]] := rfl
  have hn1_7 : isNormCNF [[5, 6], [6, 9], [8, 9], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 false = [[9], [10], [5, 6], [5, 7]] := rfl
  have hn0_8 : isNormCNF [[9], [10], [5, 6], [5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 8 true = [[5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn1_8 : isNormCNF [[5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_9 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 false = [[6], [8], [5, 7], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [5, 7], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 9 true = [[5, 6], [5, 7], [7, 10], [8, 10]] := rfl
  have hn1_9 : isNormCNF [[5, 6], [5, 7], [7, 10], [8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 false = [[7], [8], [5, 6], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [8], [5, 6], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [8, 10]] 10 true = [[5, 6], [5, 7], [6, 9], [8, 9]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [5, 7], [6, 9], [8, 9]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_778 rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_778 rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_778 rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_778 rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_783) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_778 rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_784) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_779)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_787 rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_787 rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_787 rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_783) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_787 rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_784) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_780)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_790 rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_790 rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_783) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_790 rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_784) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_781)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_793 rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_783) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_793 rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_784) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_796 rfl (le_of_ble rfl) s_COVER_Q3_19_783) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_784) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_783) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_783)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_798 : FcLB (evalCNF [[5, 6], [5, 7], [8, 9], [8, 10], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_797

theorem s_COVER_Q3_19_799 : FcLB (evalCNF [[5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_798

theorem s_COVER_Q3_19_800 : FcLB (evalCNF [[8, 9], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_801 : FcLB (evalCNF [[6], [8, 9], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_800

theorem s_COVER_Q3_19_802 : FcLB (evalCNF [[8, 9], [8, 10], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_803 : FcLB (evalCNF [[5, 6], [8, 9], [8, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_801 s_COVER_Q3_19_802

theorem s_COVER_Q3_19_804 : FcLB (evalCNF [[8, 9], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_805 : FcLB (evalCNF [[5, 6], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_806 : FcLB (evalCNF [[6], [8, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_77

theorem s_COVER_Q3_19_807 : FcLB (evalCNF [[5], [10, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_808 : FcLB (evalCNF [[5, 6], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_807

theorem s_COVER_Q3_19_809 : FcLB (evalCNF [[9], [5, 6], [10, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_808

theorem s_COVER_Q3_19_810 : FcLB (evalCNF [[9], [10, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_75

theorem s_COVER_Q3_19_811 : FcLB (evalCNF [[6], [9], [10, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_810

theorem s_COVER_Q3_19_812 : FcLB (evalCNF [[5, 6], [8, 9], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_804 s_COVER_Q3_19_805 s_COVER_Q3_19_806 s_COVER_Q3_19_809 s_COVER_Q3_19_811

theorem s_COVER_Q3_19_813 : FcLB (evalCNF [[5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_803 s_COVER_Q3_19_812

theorem s_COVER_Q3_19_814 : FcLB (evalCNF [[5, 6], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_813

theorem s_COVER_Q3_19_815 : FcLB (evalCNF [[5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_799 s_COVER_Q3_19_814

theorem s_COVER_Q3_19_816 : FcLB (evalCNF [[5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_815

theorem s_COVER_Q3_19_817 : FcLB (evalCNF [[1, 5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_816

theorem s_COVER_Q3_19_818 : FcLB (evalCNF [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_815

theorem s_COVER_Q3_19_819 : FcLB (evalCNF [[5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_42

theorem s_COVER_Q3_19_820 : FcLB (evalCNF [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_799

theorem s_COVER_Q3_19_821 : FcLB (evalCNF [[4], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_594

theorem s_COVER_Q3_19_822 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_594

theorem s_COVER_Q3_19_823 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_821 s_COVER_Q3_19_822

theorem s_COVER_Q3_19_824 : FcLB (evalCNF [[0, 4], [5, 6], [5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_823

theorem s_COVER_Q3_19_825 : FcLB (evalCNF [[5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_799

theorem s_COVER_Q3_19_826 : FcLB (evalCNF [[5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_798

theorem s_COVER_Q3_19_827 : FcLB (evalCNF [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_826

theorem s_COVER_Q3_19_828 : FcLB (evalCNF [[2], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_594

theorem s_COVER_Q3_19_829 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_594

theorem s_COVER_Q3_19_830 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_828 s_COVER_Q3_19_829

theorem s_COVER_Q3_19_831 : FcLB (evalCNF [[0, 2], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_830

theorem s_COVER_Q3_19_832 : FcLB (evalCNF [[9, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_833 : FcLB (evalCNF [[4], [9, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_832

theorem s_COVER_Q3_19_834 : FcLB (evalCNF [[2], [4], [9, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_833

theorem s_COVER_Q3_19_835 : FcLB (evalCNF [[0, 4], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_836 : FcLB (evalCNF [[0, 2], [2, 9], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_837 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_838 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_839 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_840 : FcLB (evalCNF [[9], [4, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_12

theorem s_COVER_Q3_19_841 : FcLB (evalCNF [[0], [9], [4, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_840

theorem s_COVER_Q3_19_842 : FcLB (evalCNF [[10], [2, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_101

theorem s_COVER_Q3_19_843 : FcLB (evalCNF [[0], [10], [2, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_842

theorem s_COVER_Q3_19_844 : FcLB (evalCNF [[0, 4], [4, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_845 : FcLB (evalCNF [[11], [0, 4], [4, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_844

theorem s_COVER_Q3_19_846 : FcLB (evalCNF [[2], [11], [0, 4], [4, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_845

theorem s_COVER_Q3_19_847 : FcLB (evalCNF [[0, 2], [2, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_19_848 : FcLB (evalCNF [[11], [0, 2], [2, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_847

theorem s_COVER_Q3_19_849 : FcLB (evalCNF [[4], [11], [0, 2], [2, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_848

theorem s_COVER_Q3_19_850 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 0 false = [[2], [4], [9, 11], [10, 11]] := rfl
  have hn0_0 : isNormCNF [[2], [4], [9, 11], [10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 0 true = [[2, 9], [4, 10], [9, 11], [10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 2 false = [[0], [9], [4, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [4, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 2 true = [[0, 4], [4, 10], [9, 11], [10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [4, 10], [9, 11], [10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 4 false = [[0], [10], [2, 9], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [10], [2, 9], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 4 true = [[0, 2], [2, 9], [9, 11], [10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 9], [9, 11], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 9 false = [[2], [11], [0, 4], [4, 10]] := rfl
  have hn0_9 : isNormCNF [[2], [11], [0, 4], [4, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 9 true = [[0, 2], [0, 4], [4, 10], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 4], [4, 10], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 10 false = [[4], [11], [0, 2], [2, 9]] := rfl
  have hn0_10 : isNormCNF [[4], [11], [0, 2], [2, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 10 true = [[0, 2], [0, 4], [2, 9], [9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 4], [2, 9], [9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 11 false = [[9], [10], [0, 2], [0, 4]] := rfl
  have hn0_11 : isNormCNF [[9], [10], [0, 2], [0, 4]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]] 11 true = [[0, 2], [0, 4], [2, 9], [4, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_834 rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_834 rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_834 rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_834 rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_838) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_834 rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_839) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_424)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_841 rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_841 rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_841 rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_838) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_841 rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_839) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_835)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_843 rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_843 rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_838) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_843 rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_839) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_836)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_846 rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_838) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_846 rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_839) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_837)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_849 rfl (le_of_ble rfl) s_COVER_Q3_19_838) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_839) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_838) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_838)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_851 : FcLB (evalCNF [[0, 2], [0, 4], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_850

theorem s_COVER_Q3_19_852 : FcLB (evalCNF [[0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_851

theorem s_COVER_Q3_19_853 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_852

theorem s_COVER_Q3_19_854 : FcLB (evalCNF [[2], [4], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_821

theorem s_COVER_Q3_19_855 : FcLB (evalCNF [[5], [0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_852

theorem s_COVER_Q3_19_856 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_857 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_858 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_857

theorem s_COVER_Q3_19_859 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_856 s_COVER_Q3_19_858

theorem s_COVER_Q3_19_860 : FcLB (evalCNF [[7], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_859

theorem s_COVER_Q3_19_861 : FcLB (evalCNF [[0, 2], [0, 4], [7, 10], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_859

theorem s_COVER_Q3_19_862 : FcLB (evalCNF [[0, 2], [0, 4], [5, 7], [7, 10], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_860 s_COVER_Q3_19_861

theorem s_COVER_Q3_19_863 : FcLB (evalCNF [[0, 2], [0, 4], [5, 7], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_862

theorem s_COVER_Q3_19_864 : FcLB (evalCNF [[0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_851

theorem s_COVER_Q3_19_865 : FcLB (evalCNF [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_864

theorem s_COVER_Q3_19_866 : FcLB (evalCNF [[6], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_859

theorem s_COVER_Q3_19_867 : FcLB (evalCNF [[0, 2], [0, 4], [6, 9], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_859

theorem s_COVER_Q3_19_868 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [6, 9], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_866 s_COVER_Q3_19_867

theorem s_COVER_Q3_19_869 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_868

theorem s_COVER_Q3_19_870 : FcLB (evalCNF [[4], [5, 6], [5, 7], [6, 9], [7, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_782

theorem s_COVER_Q3_19_871 : FcLB (evalCNF [[2], [4], [5, 6], [5, 7], [6, 9], [7, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_870

theorem s_COVER_Q3_19_872 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_873 : FcLB (evalCNF [[10], [5, 6], [5, 7], [6, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_872

theorem s_COVER_Q3_19_874 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_873 s_COVER_Q3_19_782

theorem s_COVER_Q3_19_875 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_874

theorem s_COVER_Q3_19_876 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_874

theorem s_COVER_Q3_19_877 : FcLB (evalCNF [[9], [5, 6], [5, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_592

theorem s_COVER_Q3_19_878 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [6, 9], [7, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_877 s_COVER_Q3_19_782

theorem s_COVER_Q3_19_879 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_878

theorem s_COVER_Q3_19_880 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_881 : FcLB (evalCNF [[10], [0, 2], [0, 4], [2, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_880

theorem s_COVER_Q3_19_882 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [7, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_881 s_COVER_Q3_19_839

theorem s_COVER_Q3_19_883 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_882

theorem s_COVER_Q3_19_884 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 7], [7, 10]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_882

theorem s_COVER_Q3_19_885 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_886 : FcLB (evalCNF [[9], [0, 2], [0, 4], [4, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_885

theorem s_COVER_Q3_19_887 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_886 s_COVER_Q3_19_839

theorem s_COVER_Q3_19_888 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [6, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_887

theorem s_COVER_Q3_19_889 : FcLB (evalCNF [[4], [5, 6], [5, 7], [7, 10]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_592

theorem s_COVER_Q3_19_890 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_891 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [7, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_889 s_COVER_Q3_19_890

theorem s_COVER_Q3_19_892 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10], [5, 6], [5, 7], [7, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_891

theorem s_COVER_Q3_19_893 : FcLB (evalCNF [[2], [5, 6], [5, 7], [6, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_872

theorem s_COVER_Q3_19_894 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_895 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_893 s_COVER_Q3_19_894

theorem s_COVER_Q3_19_896 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [5, 6], [5, 7], [6, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_895

theorem s_COVER_Q3_19_897 : FcLB (evalCNF [[9], [4, 10], [5, 6], [5, 7], [7, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_890

theorem s_COVER_Q3_19_898 : FcLB (evalCNF [[0], [9], [4, 10], [5, 6], [5, 7], [7, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_897

theorem s_COVER_Q3_19_899 : FcLB (evalCNF [[10], [2, 9], [5, 6], [5, 7], [6, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_894

theorem s_COVER_Q3_19_900 : FcLB (evalCNF [[0], [10], [2, 9], [5, 6], [5, 7], [6, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_899

theorem s_COVER_Q3_19_901 : FcLB (evalCNF [[7], [0, 2], [0, 4], [2, 9], [4, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_839

theorem s_COVER_Q3_19_902 : FcLB (evalCNF [[6], [7], [0, 2], [0, 4], [2, 9], [4, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_901

theorem s_COVER_Q3_19_903 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_904 : FcLB (evalCNF [[9], [0, 2], [0, 4], [4, 10], [7, 10]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_903

theorem s_COVER_Q3_19_905 : FcLB (evalCNF [[5], [9], [0, 2], [0, 4], [4, 10], [7, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_904

theorem s_COVER_Q3_19_906 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_907 : FcLB (evalCNF [[10], [0, 2], [0, 4], [2, 9], [6, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_906

theorem s_COVER_Q3_19_908 : FcLB (evalCNF [[5], [10], [0, 2], [0, 4], [2, 9], [6, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_907

theorem s_COVER_Q3_19_909 : FcLB (evalCNF [[0, 4], [4, 10], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_910 : FcLB (evalCNF [[6], [0, 4], [4, 10], [5, 7], [7, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_909

theorem s_COVER_Q3_19_911 : FcLB (evalCNF [[2], [6], [0, 4], [4, 10], [5, 7], [7, 10]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_910

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_912 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]]) 11 :=
  have hn : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 0 false = [[2], [4], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn0_0 : isNormCNF [[2], [4], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 0 true = [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 2 false = [[0], [9], [4, 10], [5, 6], [5, 7], [7, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [4, 10], [5, 6], [5, 7], [7, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 2 true = [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 4], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 4 false = [[0], [10], [2, 9], [5, 6], [5, 7], [6, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [10], [2, 9], [5, 6], [5, 7], [6, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 4 true = [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 5 false = [[6], [7], [0, 2], [0, 4], [2, 9], [4, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [7], [0, 2], [0, 4], [2, 9], [4, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 5 true = [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9], [7, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 6 false = [[5], [9], [0, 2], [0, 4], [4, 10], [7, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [0, 2], [0, 4], [4, 10], [7, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 6 true = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 7], [7, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 7 false = [[5], [10], [0, 2], [0, 4], [2, 9], [6, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [0, 2], [0, 4], [2, 9], [6, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 7 true = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [6, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [6, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 9 false = [[2], [6], [0, 4], [4, 10], [5, 7], [7, 10]] := rfl
  have hn0_9 : isNormCNF [[2], [6], [0, 4], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 9 true = [[0, 2], [0, 4], [4, 10], [5, 6], [5, 7], [7, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 4], [4, 10], [5, 6], [5, 7], [7, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 10 false = [[4], [7], [0, 2], [2, 9], [5, 6], [6, 9]] := rfl
  have hn0_10 : isNormCNF [[4], [7], [0, 2], [2, 9], [5, 6], [6, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] 10 true = [[0, 2], [0, 4], [2, 9], [5, 6], [5, 7], [6, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 4], [2, 9], [5, 6], [5, 7], [6, 9]] = true := rfl
  cnf_first_gate (vs := [0, 2, 4, 5, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_871 rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_898 rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_898 rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_898 rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_898 rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_898 rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_898 rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_876)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_900 rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_900 rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_900 rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_900 rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_900 rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_879)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_902 rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_902 rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_902 rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_902 rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_883)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_905 rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_905 rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_905 rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_884)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_908 rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_908 rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_888)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_911 rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_896) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_892)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_913 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_912

theorem s_COVER_Q3_19_914 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_915 : FcLB (evalCNF [[9], [4, 10], [5, 6], [5, 7], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_914

theorem s_COVER_Q3_19_916 : FcLB (evalCNF [[5, 6], [5, 7], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_917 : FcLB (evalCNF [[10], [5, 6], [5, 7], [6, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_916

theorem s_COVER_Q3_19_918 : FcLB (evalCNF [[4, 10], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_917 s_COVER_Q3_19_591

theorem s_COVER_Q3_19_919 : FcLB (evalCNF [[2], [4, 10], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_918

theorem s_COVER_Q3_19_920 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_921 : FcLB (evalCNF [[10], [2, 9], [5, 6], [5, 7], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_920

theorem s_COVER_Q3_19_922 : FcLB (evalCNF [[5, 6], [5, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_923 : FcLB (evalCNF [[9], [5, 6], [5, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_922

theorem s_COVER_Q3_19_924 : FcLB (evalCNF [[5, 6], [5, 7], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_925 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_923 s_COVER_Q3_19_924

theorem s_COVER_Q3_19_926 : FcLB (evalCNF [[4], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_925

theorem s_COVER_Q3_19_927 : FcLB (evalCNF [[2, 9], [4, 10], [9, 11], [7, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_928 : FcLB (evalCNF [[5], [2, 9], [4, 10], [9, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_927

theorem s_COVER_Q3_19_929 : FcLB (evalCNF [[4, 10], [5, 7], [7, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_930 : FcLB (evalCNF [[2], [4, 10], [5, 7], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_929

theorem s_COVER_Q3_19_931 : FcLB (evalCNF [[2, 9], [4, 10], [5, 7], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_930

theorem s_COVER_Q3_19_932 : FcLB (evalCNF [[2, 9], [4, 10], [6, 9, 11], [7, 10, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_933 : FcLB (evalCNF [[2, 9], [4, 10], [10, 11], [6, 9, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_934 : FcLB (evalCNF [[5], [2, 9], [4, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_933

theorem s_COVER_Q3_19_935 : FcLB (evalCNF [[2, 9], [5, 6], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_936 : FcLB (evalCNF [[4], [2, 9], [5, 6], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_935

theorem s_COVER_Q3_19_937 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_936

theorem s_COVER_Q3_19_938 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Q3_19_939 : FcLB (evalCNF [[4, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_938

theorem s_COVER_Q3_19_940 : FcLB (evalCNF [[2], [4, 10]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_939

theorem s_COVER_Q3_19_941 : FcLB (evalCNF [[2, 9], [4, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_940

theorem s_COVER_Q3_19_942 : FcLB (evalCNF [[7], [2, 9], [4, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_941

theorem s_COVER_Q3_19_943 : FcLB (evalCNF [[6], [7], [2, 9], [4, 10]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_942

set_option maxHeartbeats 4000000 in
theorem s_COVER_Q3_19_944 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  have hn : isNormCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[9], [4, 10], [5, 6], [5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[9], [4, 10], [5, 6], [5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_4 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 4 false = [[10], [2, 9], [5, 6], [5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[10], [2, 9], [5, 6], [5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 4 true = [[2, 9], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 9], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [7], [2, 9], [4, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [7], [2, 9], [4, 10]] = true := rfl
  have hr1_5 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[2, 9], [4, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [4, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [2, 9], [4, 10], [9, 11], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [2, 9], [4, 10], [9, 11], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[2, 9], [4, 10], [5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 9], [4, 10], [5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[5], [2, 9], [4, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[5], [2, 9], [4, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[2, 9], [4, 10], [5, 6], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 9], [4, 10], [5, 6], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[2], [4, 10], [5, 6], [5, 7], [6, 11], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [4, 10], [5, 6], [5, 7], [6, 11], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[4, 10], [5, 6], [5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[4, 10], [5, 6], [5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[4], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[4], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[2, 9], [5, 6], [5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[2, 9], [5, 6], [5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] := rfl
  have hn0_11 : isNormCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9], [7, 10]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[2, 9], [4, 10], [5, 6], [5, 7]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [4, 10], [5, 6], [5, 7]] = true := rfl
  cnf_first_gate_ext (vs := [2, 4, 5, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_COVER_Q3_19_822))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_915)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_822))) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829)) (fg_ext_base (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km4 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829)) (fg_ext_base (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_COVER_Q3_19_829))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_921)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_829))) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931)) (fg_ext_base (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932)) (fg_ext_base (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926)) (fg_ext_base (fg_km4 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (fg_km13 (U := [(2, false), (4, false), (9, true), (10, true), (11, true)]) (R := [(9, true), (10, true)]) hn hn1_11 hr0_5 hr1_5 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875 rfl (le_of_ble rfl) s_COVER_Q3_19_932 rfl (le_of_ble rfl) s_COVER_Q3_19_943 rfl (forall_mem_cons (f1Mem_of_cnf (v := 2) (c := false) hn rfl hr1_2 rfl (le_of_ble rfl) s_COVER_Q3_19_822) (forall_mem_cons (f1Mem_of_cnf (v := 4) (c := false) hn rfl hr1_4 rfl (le_of_ble rfl) s_COVER_Q3_19_829) (forall_mem_cons (f1Mem_of_cnf (v := 9) (c := true) hn rfl hr0_9 rfl (le_of_ble rfl) s_COVER_Q3_19_919) (forall_mem_cons (f1Mem_of_cnf (v := 10) (c := true) hn rfl hr0_10 rfl (le_of_ble rfl) s_COVER_Q3_19_926) (forall_mem_cons (f1Mem_of_cnf (v := 11) (c := true) hn rfl hr0_11 rfl (le_of_ble rfl) s_COVER_Q3_19_875) forall_mem_nil))))) rfl rfl (le_of_ble rfl) s_COVER_Q3_19_791) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_932))) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931)) (fg_ext_base (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_928)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_931))) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937)) (fg_ext_base (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_934)) (fg_ext_base (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_937))) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926)) (fg_ext_base (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919))) (forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919)) (fg_ext_base (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (fg_ext_base (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_919))) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_ext_base (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926)) (fg_ext_base (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926)) (fg_ext_base (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_875)) (fg_ext_base (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_19_926))) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_19_945 : FcLB (evalCNF [[5, 6], [5, 7], [6, 11], [8, 10], [7, 10, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_917 s_COVER_Q3_19_591

theorem s_COVER_Q3_19_946 : FcLB (evalCNF [[2, 8], [5, 6], [5, 7], [6, 11], [8, 10], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_945

theorem s_COVER_Q3_19_947 : FcLB (evalCNF [[0], [2, 8], [5, 6], [5, 7], [6, 11], [8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_946

theorem s_COVER_Q3_19_948 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_918

theorem s_COVER_Q3_19_949 : FcLB (evalCNF [[2], [0, 4], [4, 10], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_948

theorem s_COVER_Q3_19_950 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_951 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_952 : FcLB (evalCNF [[0], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_591

theorem s_COVER_Q3_19_953 : FcLB (evalCNF [[0, 2], [5, 6], [5, 7], [6, 11], [7, 10, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_952

theorem s_COVER_Q3_19_954 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [5, 6], [5, 7], [6, 11], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_947 s_COVER_Q3_19_949 s_COVER_Q3_19_950 s_COVER_Q3_19_951 s_COVER_Q3_19_953

theorem s_COVER_Q3_19_955 : FcLB (evalCNF [[0, 4], [4, 10], [5, 6], [5, 7], [7, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_891

theorem s_COVER_Q3_19_956 : FcLB (evalCNF [[0, 4], [5, 6], [5, 7], [4, 8, 10], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_955

theorem s_COVER_Q3_19_957 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_956

theorem s_COVER_Q3_19_958 : FcLB (evalCNF [[5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_923 s_COVER_Q3_19_924

theorem s_COVER_Q3_19_959 : FcLB (evalCNF [[4, 8], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_958

theorem s_COVER_Q3_19_960 : FcLB (evalCNF [[0], [4, 8], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_959

theorem s_COVER_Q3_19_961 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_925

theorem s_COVER_Q3_19_962 : FcLB (evalCNF [[4], [0, 2], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_961

theorem s_COVER_Q3_19_963 : FcLB (evalCNF [[0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_964 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_965 : FcLB (evalCNF [[0], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_924

theorem s_COVER_Q3_19_966 : FcLB (evalCNF [[0, 4], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_965

theorem s_COVER_Q3_19_967 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_19_960 s_COVER_Q3_19_962 s_COVER_Q3_19_963 s_COVER_Q3_19_964 s_COVER_Q3_19_966

theorem s_COVER_Q3_19_968 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_895

theorem s_COVER_Q3_19_969 : FcLB (evalCNF [[0, 2], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_968

theorem s_COVER_Q3_19_970 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_969

theorem s_COVER_Q3_19_971 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_912

theorem s_COVER_Q3_19_972 : FcLB (evalCNF [[6], [7], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_860

theorem s_COVER_Q3_19_973 : FcLB (evalCNF [[6, 9], [7, 10], [8, 9], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_974 : FcLB (evalCNF [[0], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_973

theorem s_COVER_Q3_19_975 : FcLB (evalCNF [[0, 4], [7, 10], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_976 : FcLB (evalCNF [[6], [0, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_975

theorem s_COVER_Q3_19_977 : FcLB (evalCNF [[0, 4], [6, 9], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_976

theorem s_COVER_Q3_19_978 : FcLB (evalCNF [[6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_979 : FcLB (evalCNF [[6, 9], [7, 10], [8, 10], [2, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_980 : FcLB (evalCNF [[0], [6, 9], [7, 10], [8, 10], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_979

theorem s_COVER_Q3_19_981 : FcLB (evalCNF [[0, 2], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_982 : FcLB (evalCNF [[7], [0, 2], [6, 9], [2, 8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_981

theorem s_COVER_Q3_19_983 : FcLB (evalCNF [[0, 2], [6, 9], [7, 10], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_982

theorem s_COVER_Q3_19_984 : FcLB (evalCNF [[0, 2], [0, 4], [7, 10], [4, 8, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_985 : FcLB (evalCNF [[9], [0, 2], [0, 4], [7, 10], [4, 8, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_984

theorem s_COVER_Q3_19_986 : FcLB (evalCNF [[0, 2], [0, 4], [6, 9], [2, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_987 : FcLB (evalCNF [[10], [0, 2], [0, 4], [6, 9], [2, 8, 9]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_986

theorem s_COVER_Q3_19_988 : FcLB (evalCNF [[6], [7, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_463

theorem s_COVER_Q3_19_989 : FcLB (evalCNF [[6, 9], [7, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_988

theorem s_COVER_Q3_19_990 : FcLB (evalCNF [[4], [6, 9], [7, 10]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_989

theorem s_COVER_Q3_19_991 : FcLB (evalCNF [[2], [4], [6, 9], [7, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_990

theorem s_COVER_Q3_19_992 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_993 : FcLB (evalCNF [[10], [0, 2], [0, 4], [2, 8]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_992

theorem s_COVER_Q3_19_994 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [7, 10], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_993 s_COVER_Q3_19_856

theorem s_COVER_Q3_19_995 : FcLB (evalCNF [[6], [0, 2], [0, 4], [2, 8], [7, 10], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_994

theorem s_COVER_Q3_19_996 : FcLB (evalCNF [[9], [0, 2], [0, 4], [4, 8]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_857

theorem s_COVER_Q3_19_997 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_19_998 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_19_996 s_COVER_Q3_19_997

theorem s_COVER_Q3_19_999 : FcLB (evalCNF [[7], [0, 2], [0, 4], [4, 8], [6, 9], [2, 8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_19_998

end FcKernel.Certs
