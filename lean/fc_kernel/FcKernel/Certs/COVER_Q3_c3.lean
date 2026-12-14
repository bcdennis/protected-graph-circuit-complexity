import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_c0
import FcKernel.Certs.COVER_Q3_c1
import FcKernel.Certs.COVER_Q3_c2

namespace FcKernel.Certs

theorem s_COVER_Q3_750 : FcLB (evalCNF [[0], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_749

theorem s_COVER_Q3_751 : FcLB (evalCNF [[0, 2], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_752 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_750 s_COVER_Q3_751

theorem s_COVER_Q3_753 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_752

theorem s_COVER_Q3_754 : FcLB (evalCNF [[3], [5, 6], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_742

theorem s_COVER_Q3_755 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_754 s_COVER_Q3_4

theorem s_COVER_Q3_756 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_755

theorem s_COVER_Q3_757 : FcLB (evalCNF [[3, 5], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_758 : FcLB (evalCNF [[0], [3, 5], [5, 6], [6, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_757

theorem s_COVER_Q3_759 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_760 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_758 s_COVER_Q3_759

theorem s_COVER_Q3_761 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_760

theorem s_COVER_Q3_762 : FcLB (evalCNF [[0, 2], [2, 8], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_763 : FcLB (evalCNF [[3], [0, 2], [2, 8], [8, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_762

theorem s_COVER_Q3_764 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_763 s_COVER_Q3_712

theorem s_COVER_Q3_765 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_764

theorem s_COVER_Q3_766 : FcLB (evalCNF [[8], [3, 5], [5, 6], [6, 11], [10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_4

theorem s_COVER_Q3_767 : FcLB (evalCNF [[0], [8], [3, 5], [5, 6], [6, 11], [10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_766

theorem s_COVER_Q3_768 : FcLB (evalCNF [[5], [2, 8], [6, 11], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_136

theorem s_COVER_Q3_769 : FcLB (evalCNF [[0], [5], [2, 8], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_768

theorem s_COVER_Q3_770 : FcLB (evalCNF [[6], [0, 2], [2, 8], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_751

theorem s_COVER_Q3_771 : FcLB (evalCNF [[3], [6], [0, 2], [2, 8], [8, 10], [10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_770

theorem s_COVER_Q3_772 : FcLB (evalCNF [[11], [0, 2], [0, 3], [2, 8], [8, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_712

theorem s_COVER_Q3_773 : FcLB (evalCNF [[5], [11], [0, 2], [0, 3], [2, 8], [8, 10]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_772

theorem s_COVER_Q3_774 : FcLB (evalCNF [[10], [0, 3], [3, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_759

theorem s_COVER_Q3_775 : FcLB (evalCNF [[2], [10], [0, 3], [3, 5], [5, 6], [6, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_774

theorem s_COVER_Q3_776 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_777 : FcLB (evalCNF [[11], [0, 2], [0, 3], [3, 5], [5, 6]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_776

theorem s_COVER_Q3_778 : FcLB (evalCNF [[8], [11], [0, 2], [0, 3], [3, 5], [5, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_777

theorem s_COVER_Q3_779 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]]) 11 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 0 false = [[2], [3], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 0 true = [[2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 2 false = [[0], [8], [3, 5], [5, 6], [6, 11], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [8], [3, 5], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 2 true = [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 3 false = [[0], [5], [2, 8], [6, 11], [8, 10], [10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5], [2, 8], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 3 true = [[0, 2], [2, 8], [5, 6], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 5 false = [[3], [6], [0, 2], [2, 8], [8, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 2], [2, 8], [8, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 5 true = [[0, 2], [0, 3], [2, 8], [6, 11], [8, 10], [10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3], [2, 8], [6, 11], [8, 10], [10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 6 false = [[5], [11], [0, 2], [0, 3], [2, 8], [8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [0, 2], [0, 3], [2, 8], [8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 6 true = [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [8, 10], [10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 8 false = [[2], [10], [0, 3], [3, 5], [5, 6], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[2], [10], [0, 3], [3, 5], [5, 6], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 8 true = [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11], [10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 11], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 10 false = [[8], [11], [0, 2], [0, 3], [3, 5], [5, 6]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [0, 2], [0, 3], [3, 5], [5, 6]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 10 true = [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 11 false = [[6], [10], [0, 2], [0, 3], [2, 8], [3, 5]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [0, 2], [0, 3], [2, 8], [3, 5]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [6, 11], [8, 10], [10, 11]] 11 true = [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [0, 3], [2, 8], [3, 5], [5, 6], [8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_736 rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_740) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_740)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_767 rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_741)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_767 rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_741)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_767 rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_741)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_767 rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_741)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_767 rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_741)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_767 rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_741) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_741)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_769 rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_769 rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_769 rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_769 rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_745)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_769 rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_745) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_745)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_771 rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_771 rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_771 rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_771 rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_748) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_748)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_773 rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_773 rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_773 rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_753) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_753)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_775 rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_756)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_775 rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_756) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_756)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_778 rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_765) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_761) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_761)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_780 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_779

theorem s_COVER_Q3_781 : FcLB (evalCNF [[5, 6], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_782 : FcLB (evalCNF [[3], [5, 6], [6, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_781

theorem s_COVER_Q3_783 : FcLB (evalCNF [[2], [3], [5, 6], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_782

theorem s_COVER_Q3_784 : FcLB (evalCNF [[2, 9], [3, 5], [5, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_785 : FcLB (evalCNF [[0, 3], [3, 5], [5, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_786 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_787 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_788 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_789 : FcLB (evalCNF [[9], [3, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_18

theorem s_COVER_Q3_790 : FcLB (evalCNF [[0], [9], [3, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_789

theorem s_COVER_Q3_791 : FcLB (evalCNF [[2, 9], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_792 : FcLB (evalCNF [[5], [2, 9], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_791

theorem s_COVER_Q3_793 : FcLB (evalCNF [[0], [5], [2, 9], [6, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_792

theorem s_COVER_Q3_794 : FcLB (evalCNF [[0, 2], [2, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_795 : FcLB (evalCNF [[6], [0, 2], [2, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_794

theorem s_COVER_Q3_796 : FcLB (evalCNF [[3], [6], [0, 2], [2, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_795

theorem s_COVER_Q3_797 : FcLB (evalCNF [[0, 2], [0, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_798 : FcLB (evalCNF [[9], [0, 2], [0, 3]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_797

theorem s_COVER_Q3_799 : FcLB (evalCNF [[5], [9], [0, 2], [0, 3]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_798

theorem s_COVER_Q3_800 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 0 false = [[2], [3], [5, 6], [6, 9]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [5, 6], [6, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 0 true = [[2, 9], [3, 5], [5, 6], [6, 9]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 2 false = [[0], [9], [3, 5], [5, 6]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [3, 5], [5, 6]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 2 true = [[0, 3], [3, 5], [5, 6], [6, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [3, 5], [5, 6], [6, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 3 false = [[0], [5], [2, 9], [6, 9]] := rfl
  have hn0_3 : isNormCNF [[0], [5], [2, 9], [6, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 3 true = [[0, 2], [2, 9], [5, 6], [6, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 9], [5, 6], [6, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 5 false = [[3], [6], [0, 2], [2, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 2], [2, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 5 true = [[0, 2], [0, 3], [2, 9], [6, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3], [2, 9], [6, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 6 false = [[5], [9], [0, 2], [0, 3]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [0, 2], [0, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 6 true = [[0, 2], [0, 3], [2, 9], [3, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3], [2, 9], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 9 false = [[2], [6], [0, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[2], [6], [0, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9]] 9 true = [[0, 2], [0, 3], [3, 5], [5, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_783 rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_784)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_783 rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_784)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_783 rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_784)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_783 rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_788) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_784)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_783 rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_776) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_784) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_784)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_790 rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_785)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_790 rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_785)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_790 rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_788) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_785)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_790 rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_776) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_785) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_785)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_793 rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_786)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_793 rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_788) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_786)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_793 rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_776) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_786) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_786)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_796 rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_788) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_787)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_796 rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_776) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_787) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_787)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_799 rfl (le_of_ble rfl) s_COVER_Q3_788) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_776) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_788) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_788)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_801 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [3, 5], [5, 6], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_800

theorem s_COVER_Q3_802 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_801

theorem s_COVER_Q3_803 : FcLB (evalCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_802

theorem s_COVER_Q3_804 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_693

theorem s_COVER_Q3_805 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_779

theorem s_COVER_Q3_806 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_692

theorem s_COVER_Q3_807 : FcLB (evalCNF [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_806

theorem s_COVER_Q3_808 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_801

theorem s_COVER_Q3_809 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_808

theorem s_COVER_Q3_810 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 9], [8, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_615

theorem s_COVER_Q3_811 : FcLB (evalCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [8, 10], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_810

theorem s_COVER_Q3_812 : FcLB (evalCNF [[0, 2], [0, 3], [2, 9], [5, 6], [6, 9], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_800

theorem s_COVER_Q3_813 : FcLB (evalCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [6, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_812

theorem s_COVER_Q3_814 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_640 s_COVER_Q3_600

theorem s_COVER_Q3_815 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_814

theorem s_COVER_Q3_816 : FcLB (evalCNF [[0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_815

theorem s_COVER_Q3_817 : FcLB (evalCNF [[0, 3], [7, 10], [3, 5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_818 : FcLB (evalCNF [[0], [7, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_233

theorem s_COVER_Q3_819 : FcLB (evalCNF [[0, 3], [7, 10]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_818

theorem s_COVER_Q3_820 : FcLB (evalCNF [[5], [0, 3], [7, 10]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_819

theorem s_COVER_Q3_821 : FcLB (evalCNF [[0, 3], [5, 6], [7, 10], [3, 5, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_491 s_COVER_Q3_817 s_COVER_Q3_493 s_COVER_Q3_820 s_COVER_Q3_241

theorem s_COVER_Q3_822 : FcLB (evalCNF [[0, 3], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_821

theorem s_COVER_Q3_823 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_822

theorem s_COVER_Q3_824 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]]) 12 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_811 s_COVER_Q3_813 s_COVER_Q3_816 s_COVER_Q3_823 s_COVER_Q3_822

theorem s_COVER_Q3_825 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [3], [5, 6], [8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[2], [3], [5, 6], [8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [5, 6], [8, 9], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[0, 3], [5, 6], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 3], [5, 6], [8, 10], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 6], [5, 7], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 2], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [0, 3], [3, 7], [8, 10], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [0, 3], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [0, 3], [8, 10], [9, 11], [2, 8, 9], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3], [8, 10], [2, 8, 9], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 false = [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 2], [0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [0, 3], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [0, 3], [2, 8], [5, 6], [6, 11], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [0, 3], [5, 6], [8, 10], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [0, 3], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [0, 3], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_733) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_804) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_809) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_695) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_695)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_685) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_694) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_694)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_697) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_706) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_706)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_729) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_730) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_730)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_733) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_733) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_733) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_733) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_732) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_733) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_733)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_809)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_780)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_804) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_804) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_804) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_804)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_809)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_805) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_805)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_809) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_809)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_826 : FcLB (evalCNF [[0, 2], [2, 8], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_727

theorem s_COVER_Q3_827 : FcLB (evalCNF [[3, 7], [4, 10], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_828 : FcLB (evalCNF [[0], [3, 7], [4, 10], [7, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_827

theorem s_COVER_Q3_829 : FcLB (evalCNF [[3, 7], [4, 10], [7, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_830 : FcLB (evalCNF [[0, 2], [3, 7], [4, 10], [7, 10], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_828 s_COVER_Q3_829

theorem s_COVER_Q3_831 : FcLB (evalCNF [[3, 7], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_832 : FcLB (evalCNF [[0, 2], [4, 10], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_833 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Q3_834 : FcLB (evalCNF [[4, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_833

theorem s_COVER_Q3_835 : FcLB (evalCNF [[3], [4, 10]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_834

theorem s_COVER_Q3_836 : FcLB (evalCNF [[3, 7], [4, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_835

theorem s_COVER_Q3_837 : FcLB (evalCNF [[0], [3, 7], [4, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_836

theorem s_COVER_Q3_838 : FcLB (evalCNF [[0], [4, 10]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_834

theorem s_COVER_Q3_839 : FcLB (evalCNF [[0, 2], [4, 10]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_838

theorem s_COVER_Q3_840 : FcLB (evalCNF [[3], [0, 2], [4, 10]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_839

theorem s_COVER_Q3_841 : FcLB (evalCNF [[0], [3], [4, 10]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_835

theorem s_COVER_Q3_842 : FcLB (evalCNF [[0, 2], [3, 7], [4, 10], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_831 s_COVER_Q3_832 s_COVER_Q3_837 s_COVER_Q3_840 s_COVER_Q3_841

theorem s_COVER_Q3_843 : FcLB (evalCNF [[0, 2], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_830 s_COVER_Q3_842

theorem s_COVER_Q3_844 : FcLB (evalCNF [[0, 2], [3, 7], [0, 3, 4], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_843

theorem s_COVER_Q3_845 : FcLB (evalCNF [[0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_826 s_COVER_Q3_844

theorem s_COVER_Q3_846 : FcLB (evalCNF [[6], [0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_845

theorem s_COVER_Q3_847 : FcLB (evalCNF [[9, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_848 : FcLB (evalCNF [[4], [9, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_847

theorem s_COVER_Q3_849 : FcLB (evalCNF [[2], [4], [9, 11], [10, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_848

theorem s_COVER_Q3_850 : FcLB (evalCNF [[0, 4], [4, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_851 : FcLB (evalCNF [[0, 2], [2, 9], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_852 : FcLB (evalCNF [[0, 2], [0, 4], [4, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_853 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_854 : FcLB (evalCNF [[9], [4, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_12

theorem s_COVER_Q3_855 : FcLB (evalCNF [[0], [9], [4, 10], [10, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_854

theorem s_COVER_Q3_856 : FcLB (evalCNF [[10], [2, 9], [9, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_101

theorem s_COVER_Q3_857 : FcLB (evalCNF [[0], [10], [2, 9], [9, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_856

theorem s_COVER_Q3_858 : FcLB (evalCNF [[0, 4], [4, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_859 : FcLB (evalCNF [[11], [0, 4], [4, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_858

theorem s_COVER_Q3_860 : FcLB (evalCNF [[2], [11], [0, 4], [4, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_859

theorem s_COVER_Q3_861 : FcLB (evalCNF [[11], [0, 2], [2, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_794

theorem s_COVER_Q3_862 : FcLB (evalCNF [[4], [11], [0, 2], [2, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_861

theorem s_COVER_Q3_863 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [10, 11]]) 8 :=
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
  cnf_first_gate (vs := [0, 2, 4, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_849 rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_849 rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_849 rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_849 rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_853) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_293)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_849 rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_650) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_293) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_293)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_855 rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_850)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_855 rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_850)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_855 rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_853) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_850)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_855 rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_650) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_850) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_850)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_857 rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_851)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_857 rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_853) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_851)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_857 rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_650) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_851) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_851)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_860 rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_853) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_852)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_860 rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_650) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_852) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_852)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_862 rfl (le_of_ble rfl) s_COVER_Q3_853) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_650) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_853) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_853)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_864 : FcLB (evalCNF [[0, 2], [0, 4], [9, 11], [10, 11], [2, 8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_863

theorem s_COVER_Q3_865 : FcLB (evalCNF [[0, 2], [0, 4], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_864

theorem s_COVER_Q3_866 : FcLB (evalCNF [[0, 2], [9, 11], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_704

theorem s_COVER_Q3_867 : FcLB (evalCNF [[0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_865 s_COVER_Q3_866

theorem s_COVER_Q3_868 : FcLB (evalCNF [[0, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_867

theorem s_COVER_Q3_869 : FcLB (evalCNF [[5], [0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_867

theorem s_COVER_Q3_870 : FcLB (evalCNF [[0, 2], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_845

theorem s_COVER_Q3_871 : FcLB (evalCNF [[3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_631

theorem s_COVER_Q3_872 : FcLB (evalCNF [[3, 5], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_871

theorem s_COVER_Q3_873 : FcLB (evalCNF [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_871

theorem s_COVER_Q3_874 : FcLB (evalCNF [[3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_352

theorem s_COVER_Q3_875 : FcLB (evalCNF [[0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_864

theorem s_COVER_Q3_876 : FcLB (evalCNF [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_875

theorem s_COVER_Q3_877 : FcLB (evalCNF [[5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_631

theorem s_COVER_Q3_878 : FcLB (evalCNF [[0, 2], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_877

theorem s_COVER_Q3_879 : FcLB (evalCNF [[0, 2], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_875

theorem s_COVER_Q3_880 : FcLB (evalCNF [[0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_864

theorem s_COVER_Q3_881 : FcLB (evalCNF [[5], [0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_880

theorem s_COVER_Q3_882 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_883 : FcLB (evalCNF [[3], [0, 2], [2, 8], [4, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_882

theorem s_COVER_Q3_884 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_885 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_883 s_COVER_Q3_884

theorem s_COVER_Q3_886 : FcLB (evalCNF [[3, 5], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_887 : FcLB (evalCNF [[0, 2], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_888 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_COVER_Q3_889 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_888

theorem s_COVER_Q3_890 : FcLB (evalCNF [[3], [4, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_889

theorem s_COVER_Q3_891 : FcLB (evalCNF [[3, 5], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_890

theorem s_COVER_Q3_892 : FcLB (evalCNF [[0], [3, 5], [4, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_891

theorem s_COVER_Q3_893 : FcLB (evalCNF [[0], [4, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_889

theorem s_COVER_Q3_894 : FcLB (evalCNF [[0, 2], [4, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_893

theorem s_COVER_Q3_895 : FcLB (evalCNF [[3], [0, 2], [4, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_894

theorem s_COVER_Q3_896 : FcLB (evalCNF [[0], [3], [4, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_890

theorem s_COVER_Q3_897 : FcLB (evalCNF [[0, 2], [3, 5], [4, 8], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_886 s_COVER_Q3_887 s_COVER_Q3_892 s_COVER_Q3_895 s_COVER_Q3_896

theorem s_COVER_Q3_898 : FcLB (evalCNF [[0, 2], [3, 5], [4, 8], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_885 s_COVER_Q3_897

theorem s_COVER_Q3_899 : FcLB (evalCNF [[11], [0, 2], [3, 5], [4, 8], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_898

theorem s_COVER_Q3_900 : FcLB (evalCNF [[0, 2], [3, 5], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_899

theorem s_COVER_Q3_901 : FcLB (evalCNF [[2], [3, 4], [3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_22

theorem s_COVER_Q3_902 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_863

theorem s_COVER_Q3_903 : FcLB (evalCNF [[5], [0, 2], [0, 4], [2, 9], [4, 10], [10, 11], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_902

theorem s_COVER_Q3_904 : FcLB (evalCNF [[5], [4, 10], [6, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_390

theorem s_COVER_Q3_905 : FcLB (evalCNF [[3, 5], [4, 10], [5, 6], [6, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_904 s_COVER_Q3_3

theorem s_COVER_Q3_906 : FcLB (evalCNF [[3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_905

theorem s_COVER_Q3_907 : FcLB (evalCNF [[2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_906

theorem s_COVER_Q3_908 : FcLB (evalCNF [[2, 9], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_909 : FcLB (evalCNF [[2, 9], [10, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_396

theorem s_COVER_Q3_910 : FcLB (evalCNF [[6], [2, 9], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_909

theorem s_COVER_Q3_911 : FcLB (evalCNF [[2, 9], [5, 6], [10, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_623 s_COVER_Q3_908 s_COVER_Q3_627 s_COVER_Q3_910 s_COVER_Q3_629

theorem s_COVER_Q3_912 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_911

theorem s_COVER_Q3_913 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [5, 6], [10, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_912

theorem s_COVER_Q3_914 : FcLB (evalCNF [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]]) 12 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_901 s_COVER_Q3_903 s_COVER_Q3_907 s_COVER_Q3_913 s_COVER_Q3_912

theorem s_COVER_Q3_915 : FcLB (evalCNF [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_779

theorem s_COVER_Q3_916 : FcLB (evalCNF [[0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_898

theorem s_COVER_Q3_917 : FcLB (evalCNF [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_916

theorem s_COVER_Q3_918 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_808

theorem s_COVER_Q3_919 : FcLB (evalCNF [[0, 2], [0, 3], [3, 5], [5, 6], [6, 9], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_800

theorem s_COVER_Q3_920 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_919

theorem s_COVER_Q3_921 : FcLB (evalCNF [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_920

theorem s_COVER_Q3_922 : FcLB (evalCNF [[0, 2], [3, 5], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_898

theorem s_COVER_Q3_923 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_922

theorem s_COVER_Q3_924 : FcLB (evalCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 0 false = [[2], [3, 4], [3, 5], [5, 6], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 0 true = [[3, 5], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 false = [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [3, 5], [5, 6], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 2 true = [[3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 false = [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 2], [0, 4], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 3 true = [[0, 2], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [10, 11], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 false = [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [3, 5], [5, 6], [8, 10], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 4 true = [[0, 2], [3, 5], [5, 6], [10, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 false = [[3], [6], [0, 2], [10, 11], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [0, 2], [10, 11], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 5 true = [[0, 2], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 false = [[5], [0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [9, 11], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 6 true = [[0, 2], [3, 5], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [3, 5], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 false = [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 8 true = [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 false = [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [2, 8], [3, 5], [5, 6], [6, 11], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 9 true = [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 false = [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 10 true = [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 false = [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] 11 true = [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [3, 5], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_353) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_872) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_872)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_873) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_874) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_874)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_876) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_878) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_878)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_879)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_780) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_923)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_900) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_879) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_879)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_879) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_879)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_879) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_879)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_918) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_879) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_879)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_923) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_879) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_879)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_900) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_900) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_900) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_881) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_900) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_900)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_914)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_923)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_918)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_915) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_923)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_918) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_918)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_925 : FcLB (evalCNF [[2], [3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_23

theorem s_COVER_Q3_926 : FcLB (evalCNF [[5, 6], [5, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_927 : FcLB (evalCNF [[9], [5, 6], [5, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_926

theorem s_COVER_Q3_928 : FcLB (evalCNF [[5, 6], [5, 7], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_929 : FcLB (evalCNF [[2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_927 s_COVER_Q3_928

theorem s_COVER_Q3_930 : FcLB (evalCNF [[5, 6], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_931 : FcLB (evalCNF [[2, 9], [7, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_932 : FcLB (evalCNF [[9], [5, 6], [7, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_33

theorem s_COVER_Q3_933 : FcLB (evalCNF [[2], [7, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_934 : FcLB (evalCNF [[2, 9], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_933

theorem s_COVER_Q3_935 : FcLB (evalCNF [[6], [2, 9], [7, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_934

theorem s_COVER_Q3_936 : FcLB (evalCNF [[9], [7, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_937 : FcLB (evalCNF [[6], [9], [7, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_936

theorem s_COVER_Q3_938 : FcLB (evalCNF [[2, 9], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_930 s_COVER_Q3_931 s_COVER_Q3_932 s_COVER_Q3_935 s_COVER_Q3_937

theorem s_COVER_Q3_939 : FcLB (evalCNF [[2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_929 s_COVER_Q3_938

theorem s_COVER_Q3_940 : FcLB (evalCNF [[2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_939

theorem s_COVER_Q3_941 : FcLB (evalCNF [[2, 9], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_940

theorem s_COVER_Q3_942 : FcLB (evalCNF [[4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_23

theorem s_COVER_Q3_943 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_940

theorem s_COVER_Q3_944 : FcLB (evalCNF [[0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_843

theorem s_COVER_Q3_945 : FcLB (evalCNF [[6], [0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_944

theorem s_COVER_Q3_946 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [9, 11], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_863

theorem s_COVER_Q3_947 : FcLB (evalCNF [[0, 2], [0, 4], [2, 9], [4, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_946

theorem s_COVER_Q3_948 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_947

theorem s_COVER_Q3_949 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_946

theorem s_COVER_Q3_950 : FcLB (evalCNF [[5], [0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_949

theorem s_COVER_Q3_951 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_944

theorem s_COVER_Q3_952 : FcLB (evalCNF [[4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_441

theorem s_COVER_Q3_953 : FcLB (evalCNF [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_952

theorem s_COVER_Q3_954 : FcLB (evalCNF [[6], [0, 2], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_843

theorem s_COVER_Q3_955 : FcLB (evalCNF [[0, 2], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_954

theorem s_COVER_Q3_956 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_939

theorem s_COVER_Q3_957 : FcLB (evalCNF [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_956

theorem s_COVER_Q3_958 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_802

theorem s_COVER_Q3_959 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_681

theorem s_COVER_Q3_960 : FcLB (evalCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [3, 4], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 0 true = [[2, 9], [4, 10], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [9], [4, 10], [5, 6], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [9], [4, 10], [5, 6], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 2 true = [[4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 false = [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [2, 9], [4, 10], [5, 6], [5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 4 false = [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[10], [0, 2], [0, 3], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 2], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [2, 9], [5, 6], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [2, 9], [3, 7], [4, 10], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [2, 9], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [2, 9], [4, 10], [9, 11], [0, 3, 4], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [2, 9], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [2, 9], [4, 10], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 2], [2, 9], [3, 5], [4, 10], [5, 6], [10, 11], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 false = [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2], [4, 10], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 false = [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [2, 9], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [2, 9], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_11 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_925) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_941) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_941)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km4 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_948) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_951) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_955) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_958) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km4 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_942) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_942)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_682)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_682) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_682)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_803) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_943) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_943)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_948) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_948) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_948) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_948) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_945) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_948) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_948)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_951) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_951) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_951) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_950) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_951) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_951)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_958)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_914) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_914)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_955) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_953) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_955) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_955)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_958) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_958)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_961 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_805

theorem s_COVER_Q3_962 : FcLB (evalCNF [[5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_632

theorem s_COVER_Q3_963 : FcLB (evalCNF [[0, 2], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_962

theorem s_COVER_Q3_964 : FcLB (evalCNF [[5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_927 s_COVER_Q3_928

theorem s_COVER_Q3_965 : FcLB (evalCNF [[7, 11], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_966 : FcLB (evalCNF [[5, 6], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_967 : FcLB (evalCNF [[8], [7, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_31

theorem s_COVER_Q3_968 : FcLB (evalCNF [[7, 11], [8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_967

theorem s_COVER_Q3_969 : FcLB (evalCNF [[6], [7, 11], [8, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_968

theorem s_COVER_Q3_970 : FcLB (evalCNF [[5], [8, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_504

theorem s_COVER_Q3_971 : FcLB (evalCNF [[5, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_970

theorem s_COVER_Q3_972 : FcLB (evalCNF [[11], [5, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_971

theorem s_COVER_Q3_973 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_504

theorem s_COVER_Q3_974 : FcLB (evalCNF [[6], [11], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_973

theorem s_COVER_Q3_975 : FcLB (evalCNF [[5, 6], [7, 11], [8, 9], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_965 s_COVER_Q3_966 s_COVER_Q3_969 s_COVER_Q3_972 s_COVER_Q3_974

theorem s_COVER_Q3_976 : FcLB (evalCNF [[5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_964 s_COVER_Q3_975

theorem s_COVER_Q3_977 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_976

theorem s_COVER_Q3_978 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_977

theorem s_COVER_Q3_979 : FcLB (evalCNF [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_977

theorem s_COVER_Q3_980 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_451

theorem s_COVER_Q3_981 : FcLB (evalCNF [[4, 8], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_964

theorem s_COVER_Q3_982 : FcLB (evalCNF [[0], [4, 8], [5, 6], [5, 7], [7, 11], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_981

theorem s_COVER_Q3_983 : FcLB (evalCNF [[0, 2], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_929

theorem s_COVER_Q3_984 : FcLB (evalCNF [[4], [0, 2], [2, 9], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_983

theorem s_COVER_Q3_985 : FcLB (evalCNF [[0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_986 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_987 : FcLB (evalCNF [[0], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_928

theorem s_COVER_Q3_988 : FcLB (evalCNF [[0, 4], [5, 6], [5, 7], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_987

theorem s_COVER_Q3_989 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_982 s_COVER_Q3_984 s_COVER_Q3_985 s_COVER_Q3_986 s_COVER_Q3_988

theorem s_COVER_Q3_990 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_975

theorem s_COVER_Q3_991 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_990

theorem s_COVER_Q3_992 : FcLB (evalCNF [[5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_938

theorem s_COVER_Q3_993 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_992

theorem s_COVER_Q3_994 : FcLB (evalCNF [[4], [5, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_930

theorem s_COVER_Q3_995 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_994

theorem s_COVER_Q3_996 : FcLB (evalCNF [[2], [4, 8], [5, 6], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_995

theorem s_COVER_Q3_997 : FcLB (evalCNF [[0], [5, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_930

theorem s_COVER_Q3_998 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_997

theorem s_COVER_Q3_999 : FcLB (evalCNF [[8], [0, 2], [5, 6], [7, 11], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_998

end FcKernel.Certs
