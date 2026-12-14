import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2

namespace FcKernel.Certs

theorem s_COVER_M8_750 : FcLB (evalCNF [[5], [10], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_653

theorem s_COVER_M8_751 : FcLB (evalCNF [[1, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_744 s_COVER_M8_745 s_COVER_M8_747 s_COVER_M8_749 s_COVER_M8_750

theorem s_COVER_M8_752 : FcLB (evalCNF [[0], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_751

theorem s_COVER_M8_753 : FcLB (evalCNF [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_752

theorem s_COVER_M8_754 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_650

theorem s_COVER_M8_755 : FcLB (evalCNF [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_754

theorem s_COVER_M8_756 : FcLB (evalCNF [[3, 8], [3, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_757 : FcLB (evalCNF [[0], [3, 8], [3, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_756

theorem s_COVER_M8_758 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_759 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11], [6, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_757 s_COVER_M8_758

theorem s_COVER_M8_760 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_759

theorem s_COVER_M8_761 : FcLB (evalCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_760

theorem s_COVER_M8_762 : FcLB (evalCNF [[0, 8], [3, 8], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_739 s_COVER_M8_740

theorem s_COVER_M8_763 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_762

theorem s_COVER_M8_764 : FcLB (evalCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_763

theorem s_COVER_M8_765 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [5, 10], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_681 s_COVER_M8_0

theorem s_COVER_M8_766 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_765

theorem s_COVER_M8_767 : FcLB (evalCNF [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_766

theorem s_COVER_M8_768 : FcLB (evalCNF [[0, 8], [1, 10], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_769 : FcLB (evalCNF [[0, 8], [1, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_380

theorem s_COVER_M8_770 : FcLB (evalCNF [[9], [0, 8], [1, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_769

theorem s_COVER_M8_771 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_768 s_COVER_M8_498 s_COVER_M8_770 s_COVER_M8_554 s_COVER_M8_555

theorem s_COVER_M8_772 : FcLB (evalCNF [[6], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_771

theorem s_COVER_M8_773 : FcLB (evalCNF [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_772

theorem s_COVER_M8_774 : FcLB (evalCNF [[8], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_499

theorem s_COVER_M8_775 : FcLB (evalCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_774

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_776 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 0 false = [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 0 true = [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 1 false = [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 1 true = [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 3 false = [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 3 true = [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 10], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 5 false = [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 5 true = [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 6 false = [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [1, 10], [3, 8], [5, 9], [5, 10], [0, 1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 6 true = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 8 false = [[0], [3], [1, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 8 true = [[1, 10], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 8], [1, 10], [3, 8], [3, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 9 true = [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 10 false = [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 8], [3, 8], [3, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 10 true = [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 11 false = [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [0, 8], [1, 10], [5, 9], [0, 1, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] 11 true = [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [1, 10], [3, 8], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_755) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_732) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_732)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_761) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_714) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_775) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_708) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_708)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_764) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_737) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_737)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_767) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_678) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_678)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_753) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_722) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_722)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_773) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_723)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_743) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_729) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_729)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_777 : FcLB (evalCNF [[5], [0, 1], [1, 10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_698

theorem s_COVER_M8_778 : FcLB (evalCNF [[9], [1, 10], [3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_702

theorem s_COVER_M8_779 : FcLB (evalCNF [[1], [3, 8], [3, 11], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_669

theorem s_COVER_M8_780 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_715

theorem s_COVER_M8_781 : FcLB (evalCNF [[8], [1, 9], [1, 10], [3, 11], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_780

theorem s_COVER_M8_782 : FcLB (evalCNF [[1, 9], [1, 10], [5, 9], [6, 7], [7, 8], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_559

theorem s_COVER_M8_783 : FcLB (evalCNF [[3], [1, 9], [1, 10], [5, 9], [6, 7], [7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_782

theorem s_COVER_M8_784 : FcLB (evalCNF [[1, 9], [1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_785 : FcLB (evalCNF [[1, 9], [1, 10], [3, 8], [5, 9], [7, 8], [5, 6, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_786 : FcLB (evalCNF [[8], [1, 9], [1, 10], [5, 9], [5, 6, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_315

theorem s_COVER_M8_787 : FcLB (evalCNF [[1, 9], [1, 10], [3, 8], [5, 9], [5, 6, 10]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_786

theorem s_COVER_M8_788 : FcLB (evalCNF [[1, 9], [1, 10], [3, 8], [3, 11], [5, 9], [7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_781 s_COVER_M8_783 s_COVER_M8_784 s_COVER_M8_785 s_COVER_M8_787

theorem s_COVER_M8_789 : FcLB (evalCNF [[0, 1], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_186 s_COVER_M8_105

theorem s_COVER_M8_790 : FcLB (evalCNF [[0, 1], [1, 10], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_789

theorem s_COVER_M8_791 : FcLB (evalCNF [[5], [0, 1], [1, 10], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_790

theorem s_COVER_M8_792 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 10], [7, 11], [0, 7, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_793 : FcLB (evalCNF [[3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 7, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_794 : FcLB (evalCNF [[5], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_75

theorem s_COVER_M8_795 : FcLB (evalCNF [[3, 8], [3, 11], [5, 10], [7, 11], [0, 7, 8]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_794

theorem s_COVER_M8_796 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 1) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_791 s_COVER_M8_189 s_COVER_M8_792 s_COVER_M8_793 s_COVER_M8_795

theorem s_COVER_M8_797 : FcLB (evalCNF [[0, 7], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_531 s_COVER_M8_683

theorem s_COVER_M8_798 : FcLB (evalCNF [[3], [0, 7], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_797

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_799 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 0 false = [[1, 9], [1, 10], [3, 8], [3, 11], [5, 9], [7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [1, 10], [3, 8], [3, 11], [5, 9], [7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 0 true = [[1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 1 false = [[10], [0, 9], [3, 8], [3, 11], [5, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 9], [3, 8], [3, 11], [5, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 1 true = [[3, 8], [3, 11], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [3, 11], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 3 false = [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [11], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 3 true = [[1, 10], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 10], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 5 false = [[9], [1, 10], [3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [1, 10], [3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 5 true = [[1, 10], [3, 8], [3, 11], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 10], [3, 8], [3, 11], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 6 false = [[1, 10], [3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hr1_6 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 6 true = [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8]] := rfl
  have hr0_7 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 7 true = [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 8 false = [[3], [0, 7], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 8 true = [[1, 10], [3, 11], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [5, 9], [0, 1, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 9 false = [[5], [0, 1], [1, 10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [1, 10], [3, 8], [3, 11], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 9 true = [[1, 10], [3, 8], [3, 11], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 10], [3, 8], [3, 11], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 10 false = [[1], [3, 8], [3, 11], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [3, 8], [3, 11], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 10 true = [[3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 11 false = [[3], [1, 10], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[3], [1, 10], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] 11 true = [[1, 10], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 10], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_670) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_689) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_689)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_689)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_689) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_689)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_788) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_689) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_689)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_670) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_670)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_670) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_670)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_670) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_670) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_704) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_670) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_670)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km3 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_624) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_624)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_703) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_685) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_685)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_699) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_699)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_796) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_679) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_679)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_777) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_685)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_798) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_691) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_691)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_685) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_562) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_685)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_695) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_695)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_800 : FcLB (evalCNF [[3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_253

theorem s_COVER_M8_801 : FcLB (evalCNF [[3, 8], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_800

theorem s_COVER_M8_802 : FcLB (evalCNF [[1, 2], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_803 : FcLB (evalCNF [[6, 11]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_24

theorem s_COVER_M8_804 : FcLB (evalCNF [[2], [6, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_803

theorem s_COVER_M8_805 : FcLB (evalCNF [[1, 2], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_804

theorem s_COVER_M8_806 : FcLB (evalCNF [[3], [1, 2], [6, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_805

theorem s_COVER_M8_807 : FcLB (evalCNF [[2], [3, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_20

theorem s_COVER_M8_808 : FcLB (evalCNF [[1, 2], [3, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_807

theorem s_COVER_M8_809 : FcLB (evalCNF [[11], [1, 2], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_808

theorem s_COVER_M8_810 : FcLB (evalCNF [[11], [1, 2]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_39

theorem s_COVER_M8_811 : FcLB (evalCNF [[3], [11], [1, 2]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_810

theorem s_COVER_M8_812 : FcLB (evalCNF [[1, 2], [3, 8], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_802 s_COVER_M8_239 s_COVER_M8_806 s_COVER_M8_809 s_COVER_M8_811

theorem s_COVER_M8_813 : FcLB (evalCNF [[5], [1, 2], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_812

theorem s_COVER_M8_814 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_812

theorem s_COVER_M8_815 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_813 s_COVER_M8_814

theorem s_COVER_M8_816 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [5, 9], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_815

theorem s_COVER_M8_817 : FcLB (evalCNF [[5], [2, 10], [3, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_206

theorem s_COVER_M8_818 : FcLB (evalCNF [[2, 10], [3, 8], [5, 10], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_206

theorem s_COVER_M8_819 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_817 s_COVER_M8_818

theorem s_COVER_M8_820 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_819

theorem s_COVER_M8_821 : FcLB (evalCNF [[2, 10], [5, 9], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_822 : FcLB (evalCNF [[5], [2, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_282

theorem s_COVER_M8_823 : FcLB (evalCNF [[2, 10], [5, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_822

theorem s_COVER_M8_824 : FcLB (evalCNF [[6], [2, 10], [5, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_823

theorem s_COVER_M8_825 : FcLB (evalCNF [[5], [6, 7]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_264

theorem s_COVER_M8_826 : FcLB (evalCNF [[5, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_825

theorem s_COVER_M8_827 : FcLB (evalCNF [[10], [5, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_826

theorem s_COVER_M8_828 : FcLB (evalCNF [[10], [5, 9]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_507

theorem s_COVER_M8_829 : FcLB (evalCNF [[6], [10], [5, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_828

theorem s_COVER_M8_830 : FcLB (evalCNF [[2, 10], [5, 9], [6, 7], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_821 s_COVER_M8_519 s_COVER_M8_824 s_COVER_M8_827 s_COVER_M8_829

theorem s_COVER_M8_831 : FcLB (evalCNF [[3], [2, 10], [5, 9], [6, 7], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_830

theorem s_COVER_M8_832 : FcLB (evalCNF [[2, 3], [2, 10], [5, 9], [6, 7], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_830

theorem s_COVER_M8_833 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_831 s_COVER_M8_832

theorem s_COVER_M8_834 : FcLB (evalCNF [[2, 3], [3, 8], [5, 9], [6, 7], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_833

theorem s_COVER_M8_835 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_732

theorem s_COVER_M8_836 : FcLB (evalCNF [[5, 9], [6, 7], [1, 2, 10], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_529

theorem s_COVER_M8_837 : FcLB (evalCNF [[5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_836

theorem s_COVER_M8_838 : FcLB (evalCNF [[2, 10], [2, 11], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_839 : FcLB (evalCNF [[2, 11], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_840 : FcLB (evalCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_838 s_COVER_M8_839

theorem s_COVER_M8_841 : FcLB (evalCNF [[2, 11], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_840

theorem s_COVER_M8_842 : FcLB (evalCNF [[2, 11], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_841

theorem s_COVER_M8_843 : FcLB (evalCNF [[8], [2, 11], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_842

theorem s_COVER_M8_844 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_845 : FcLB (evalCNF [[5], [2, 3], [2, 10], [3, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_844

theorem s_COVER_M8_846 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_847 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_845 s_COVER_M8_846

theorem s_COVER_M8_848 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_847

theorem s_COVER_M8_849 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_848

theorem s_COVER_M8_850 : FcLB (evalCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_849

theorem s_COVER_M8_851 : FcLB (evalCNF [[2, 10], [2, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_852 : FcLB (evalCNF [[5], [2, 10], [2, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_851

theorem s_COVER_M8_853 : FcLB (evalCNF [[2, 10], [2, 11], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_854 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_852 s_COVER_M8_853

theorem s_COVER_M8_855 : FcLB (evalCNF [[2, 10], [5, 9], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_856 : FcLB (evalCNF [[2, 10], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_857 : FcLB (evalCNF [[2, 10], [5, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_828

theorem s_COVER_M8_858 : FcLB (evalCNF [[6], [2, 10], [5, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_857

theorem s_COVER_M8_859 : FcLB (evalCNF [[10], [6, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_803

theorem s_COVER_M8_860 : FcLB (evalCNF [[2, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_859

theorem s_COVER_M8_861 : FcLB (evalCNF [[5], [2, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_860

theorem s_COVER_M8_862 : FcLB (evalCNF [[5], [6], [2, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_822

theorem s_COVER_M8_863 : FcLB (evalCNF [[2, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_855 s_COVER_M8_856 s_COVER_M8_858 s_COVER_M8_861 s_COVER_M8_862

theorem s_COVER_M8_864 : FcLB (evalCNF [[2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_854 s_COVER_M8_863

theorem s_COVER_M8_865 : FcLB (evalCNF [[5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_864

theorem s_COVER_M8_866 : FcLB (evalCNF [[5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_865

theorem s_COVER_M8_867 : FcLB (evalCNF [[5, 6], [5, 9], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_868 : FcLB (evalCNF [[3], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_867

theorem s_COVER_M8_869 : FcLB (evalCNF [[3, 11], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_870 : FcLB (evalCNF [[3, 8], [3, 11], [5, 6], [5, 9], [6, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_868 s_COVER_M8_869

theorem s_COVER_M8_871 : FcLB (evalCNF [[3, 8], [5, 6], [5, 9], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_870

theorem s_COVER_M8_872 : FcLB (evalCNF [[3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_871

theorem s_COVER_M8_873 : FcLB (evalCNF [[3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_872

theorem s_COVER_M8_874 : FcLB (evalCNF [[2, 10], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_875 : FcLB (evalCNF [[3], [2, 10], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_874

theorem s_COVER_M8_876 : FcLB (evalCNF [[2, 10], [6, 10], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_877 : FcLB (evalCNF [[2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_875 s_COVER_M8_876

theorem s_COVER_M8_878 : FcLB (evalCNF [[2, 10], [3, 8], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_879 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_880 : FcLB (evalCNF [[2, 10], [3, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_50

theorem s_COVER_M8_881 : FcLB (evalCNF [[11], [2, 10], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_880

theorem s_COVER_M8_882 : FcLB (evalCNF [[2], [6, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_652

theorem s_COVER_M8_883 : FcLB (evalCNF [[2, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_882

theorem s_COVER_M8_884 : FcLB (evalCNF [[3], [2, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_883

theorem s_COVER_M8_885 : FcLB (evalCNF [[3], [11], [2, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_203

theorem s_COVER_M8_886 : FcLB (evalCNF [[2, 10], [3, 8], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_878 s_COVER_M8_879 s_COVER_M8_881 s_COVER_M8_884 s_COVER_M8_885

theorem s_COVER_M8_887 : FcLB (evalCNF [[2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_877 s_COVER_M8_886

theorem s_COVER_M8_888 : FcLB (evalCNF [[3, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_887

theorem s_COVER_M8_889 : FcLB (evalCNF [[3, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_888

theorem s_COVER_M8_890 : FcLB (evalCNF [[2, 10], [2, 11], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_891 : FcLB (evalCNF [[2, 11], [6, 10], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_892 : FcLB (evalCNF [[2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_890 s_COVER_M8_891

theorem s_COVER_M8_893 : FcLB (evalCNF [[6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_892

theorem s_COVER_M8_894 : FcLB (evalCNF [[3, 8], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_893

theorem s_COVER_M8_895 : FcLB (evalCNF [[9], [3, 8], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_894

theorem s_COVER_M8_896 : FcLB (evalCNF [[3, 8], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_897 : FcLB (evalCNF [[3], [6, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_803

theorem s_COVER_M8_898 : FcLB (evalCNF [[3, 8], [6, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_897

theorem s_COVER_M8_899 : FcLB (evalCNF [[2], [3, 8], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_898

theorem s_COVER_M8_900 : FcLB (evalCNF [[3], [1, 2]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_407

theorem s_COVER_M8_901 : FcLB (evalCNF [[1, 2], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_900

theorem s_COVER_M8_902 : FcLB (evalCNF [[11], [1, 2], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_901

theorem s_COVER_M8_903 : FcLB (evalCNF [[11], [3, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_49

theorem s_COVER_M8_904 : FcLB (evalCNF [[2], [11], [3, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_903

theorem s_COVER_M8_905 : FcLB (evalCNF [[1, 2], [3, 8], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_896 s_COVER_M8_37 s_COVER_M8_899 s_COVER_M8_902 s_COVER_M8_904

theorem s_COVER_M8_906 : FcLB (evalCNF [[3, 8], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_905

theorem s_COVER_M8_907 : FcLB (evalCNF [[3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_906

theorem s_COVER_M8_908 : FcLB (evalCNF [[5], [3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_907

theorem s_COVER_M8_909 : FcLB (evalCNF [[5], [6, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_803

theorem s_COVER_M8_910 : FcLB (evalCNF [[5, 9], [6, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_909

theorem s_COVER_M8_911 : FcLB (evalCNF [[10], [5, 9], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_910

theorem s_COVER_M8_912 : FcLB (evalCNF [[2, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_821 s_COVER_M8_716 s_COVER_M8_824 s_COVER_M8_911 s_COVER_M8_829

theorem s_COVER_M8_913 : FcLB (evalCNF [[2, 10], [5, 9], [5, 6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_912

theorem s_COVER_M8_914 : FcLB (evalCNF [[5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_913

theorem s_COVER_M8_915 : FcLB (evalCNF [[3], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_914

theorem s_COVER_M8_916 : FcLB (evalCNF [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_888

theorem s_COVER_M8_917 : FcLB (evalCNF [[2, 10], [2, 11], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_918 : FcLB (evalCNF [[5], [2, 10], [2, 11], [6, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_917

theorem s_COVER_M8_919 : FcLB (evalCNF [[2, 10], [2, 11], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_920 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_918 s_COVER_M8_919

theorem s_COVER_M8_921 : FcLB (evalCNF [[2, 10], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_922 : FcLB (evalCNF [[5, 9], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_527

theorem s_COVER_M8_923 : FcLB (evalCNF [[10], [5, 9], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_922

theorem s_COVER_M8_924 : FcLB (evalCNF [[6], [2, 10]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_15

theorem s_COVER_M8_925 : FcLB (evalCNF [[2, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_924

theorem s_COVER_M8_926 : FcLB (evalCNF [[5], [2, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_925

theorem s_COVER_M8_927 : FcLB (evalCNF [[5], [10], [6, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_717

theorem s_COVER_M8_928 : FcLB (evalCNF [[2, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_745 s_COVER_M8_921 s_COVER_M8_923 s_COVER_M8_926 s_COVER_M8_927

theorem s_COVER_M8_929 : FcLB (evalCNF [[2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_920 s_COVER_M8_928

theorem s_COVER_M8_930 : FcLB (evalCNF [[2, 10], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_929

theorem s_COVER_M8_931 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_930

theorem s_COVER_M8_932 : FcLB (evalCNF [[2, 10], [3, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_206

theorem s_COVER_M8_933 : FcLB (evalCNF [[3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_932

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_934 : FcLB (evalCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 13 :=
  have hn : isNormCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 1 false = [[2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[2, 10], [3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 1 true = [[3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 2 false = [[1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 2 true = [[3, 8], [5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 3 false = [[8], [2, 11], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [2, 11], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 3 true = [[5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 5 false = [[9], [3, 8], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [3, 8], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 5 true = [[3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 6 false = [[3, 8], [5, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_6 : isNormCNF [[3, 8], [5, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 6 true = [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 7 false = [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 7 true = [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 8 false = [[3], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [5, 9], [1, 2, 10], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 8 true = [[5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hr0_9 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 9 false = [[5], [3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [3, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 9 true = [[3, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[3, 8], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 10 false = [[1, 2], [3, 8], [5, 6], [5, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [3, 8], [5, 6], [5, 9], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 10 true = [[3, 8], [5, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 8], [5, 9], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 11 false = [[2, 3], [3, 8], [5, 9], [6, 7], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[2, 3], [3, 8], [5, 9], [6, 7], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[3, 8], [5, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10], [6, 7, 11]] 11 true = [[3, 8], [5, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[3, 8], [5, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_873) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_835)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_873) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_873)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_873) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_873)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_873)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_873)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_835) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_835)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_835) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_835)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_835) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_835) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_835) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km5 hn hn1_5 hr1_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_837 rfl (le_of_ble rfl) s_COVER_M8_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km4 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km5 hn hn0_8 hr1_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_837 rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_843) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km4 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889) (fg_km5 hn hn0_9 hr1_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_933 rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km2_d1 hn hr1_9 rfl (le_of_ble rfl) s_COVER_M8_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_895) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km2_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_820)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_820) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_850) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_915) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_866) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_866)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_908) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_889)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_834)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_935 : FcLB (evalCNF [[0, 8], [2, 3], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_936 : FcLB (evalCNF [[0], [2], [3, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_66

theorem s_COVER_M8_937 : FcLB (evalCNF [[0, 8]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_19

theorem s_COVER_M8_938 : FcLB (evalCNF [[3], [0, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_937

theorem s_COVER_M8_939 : FcLB (evalCNF [[1], [3], [0, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_938

theorem s_COVER_M8_940 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [3, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [3, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_412 rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_412 rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_941 : FcLB (evalCNF [[0, 8], [1, 2], [2, 3], [3, 8], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_940

theorem s_COVER_M8_942 : FcLB (evalCNF [[1, 2], [2, 3], [3, 8], [0, 1, 9], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_941

theorem s_COVER_M8_943 : FcLB (evalCNF [[1, 2], [3, 8], [0, 1, 9], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_942

theorem s_COVER_M8_944 : FcLB (evalCNF [[1, 2], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_943

theorem s_COVER_M8_945 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_35 s_COVER_M8_13

theorem s_COVER_M8_946 : FcLB (evalCNF [[1, 2], [7, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_26

theorem s_COVER_M8_947 : FcLB (evalCNF [[3], [1, 2], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_946

theorem s_COVER_M8_948 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_240 s_COVER_M8_239 s_COVER_M8_947 s_COVER_M8_809 s_COVER_M8_811

theorem s_COVER_M8_949 : FcLB (evalCNF [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_135

theorem s_COVER_M8_950 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_951 : FcLB (evalCNF [[7], [0, 1], [1, 2], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_950

theorem s_COVER_M8_952 : FcLB (evalCNF [[0, 1], [3, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_953 : FcLB (evalCNF [[0, 1], [3, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_382

theorem s_COVER_M8_954 : FcLB (evalCNF [[7], [0, 1], [3, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_953

theorem s_COVER_M8_955 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_952 s_COVER_M8_57 s_COVER_M8_954 s_COVER_M8_65 s_COVER_M8_67

theorem s_COVER_M8_956 : FcLB (evalCNF [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_105

theorem s_COVER_M8_957 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 0 false = [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 0 true = [[1, 2], [3, 8], [7, 11], [2, 3, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 1 false = [[0], [2], [3, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 1 true = [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 2 false = [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 2 true = [[0, 1], [3, 8], [7, 11], [0, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 3 false = [[8], [0, 1], [1, 2], [2, 11], [7, 11]] := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 3 true = [[0, 1], [1, 2], [7, 11], [0, 7, 8]] := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 7 false = [[11], [0, 1], [0, 8], [1, 2], [3, 8]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 1], [0, 8], [1, 2], [3, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 7 true = [[0, 1], [1, 2], [3, 8], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [3, 8], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 8 false = [[3], [0, 1], [0, 7], [1, 2], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 1], [0, 7], [1, 2], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 8 true = [[0, 1], [1, 2], [7, 11], [2, 3, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 11 false = [[7], [0, 1], [1, 2], [2, 3], [3, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 11 true = [[0, 1], [1, 2], [3, 8], [0, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_945) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_948) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_949) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_949) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_948) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_948)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_951) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_951) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_956) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_955) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_945) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_945)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_945) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_945)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_945) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_945)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_951) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_945) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_945)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_951) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_951) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_249) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_958 : FcLB (evalCNF [[1, 2], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_134 s_COVER_M8_135

theorem s_COVER_M8_959 : FcLB (evalCNF [[1, 2], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_960 : FcLB (evalCNF [[1, 2], [7, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_810

theorem s_COVER_M8_961 : FcLB (evalCNF [[3], [1, 2], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_960

theorem s_COVER_M8_962 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_959 s_COVER_M8_13 s_COVER_M8_961 s_COVER_M8_23 s_COVER_M8_27

theorem s_COVER_M8_963 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_958 s_COVER_M8_962

theorem s_COVER_M8_964 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_957 s_COVER_M8_963

theorem s_COVER_M8_965 : FcLB (evalCNF [[1, 2], [3, 8], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_964

theorem s_COVER_M8_966 : FcLB (evalCNF [[2, 11], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_967 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_968 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_969 : FcLB (evalCNF [[5, 6], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_970 : FcLB (evalCNF [[2], [5, 6], [6, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_969

theorem s_COVER_M8_971 : FcLB (evalCNF [[2], [9], [5, 6], [6, 11]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_970

theorem s_COVER_M8_972 : FcLB (evalCNF [[5, 6], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_973 : FcLB (evalCNF [[1], [5, 6], [5, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_972

theorem s_COVER_M8_974 : FcLB (evalCNF [[1], [11], [5, 6], [5, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_973

theorem s_COVER_M8_975 : FcLB (evalCNF [[1, 2], [1, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_976 : FcLB (evalCNF [[5], [1, 2], [1, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_975

theorem s_COVER_M8_977 : FcLB (evalCNF [[5], [11], [1, 2], [1, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_976

theorem s_COVER_M8_978 : FcLB (evalCNF [[1, 9], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_979 : FcLB (evalCNF [[2], [1, 9], [5, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_978

theorem s_COVER_M8_980 : FcLB (evalCNF [[2], [6], [1, 9], [5, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_979

theorem s_COVER_M8_981 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_974 rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_631)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_646 rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_629)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_980 rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_980 rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_982 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [5, 9], [6, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_981

theorem s_COVER_M8_983 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_982

theorem s_COVER_M8_984 : FcLB (evalCNF [[1, 2], [5, 6], [5, 9], [0, 1, 9], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_983

theorem s_COVER_M8_985 : FcLB (evalCNF [[0, 9], [5, 6], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_986 : FcLB (evalCNF [[0, 7], [0, 9], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_987 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_988 : FcLB (evalCNF [[0, 7], [5, 6], [6, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_989 : FcLB (evalCNF [[5], [7], [0, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_147

theorem s_COVER_M8_990 : FcLB (evalCNF [[6], [9], [0, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_324

theorem s_COVER_M8_991 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_506

theorem s_COVER_M8_992 : FcLB (evalCNF [[9], [5, 6]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_991

theorem s_COVER_M8_993 : FcLB (evalCNF [[7], [9], [5, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_992

theorem s_COVER_M8_994 : FcLB (evalCNF [[0], [6], [5, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_527

theorem s_COVER_M8_995 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [5, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_996 : FcLB (evalCNF [[0, 7], [5, 6], [5, 9], [6, 7], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_995

theorem s_COVER_M8_997 : FcLB (evalCNF [[0, 7], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_996

theorem s_COVER_M8_998 : FcLB (evalCNF [[5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_997

theorem s_COVER_M8_999 : FcLB (evalCNF [[1, 2], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_998

end FcKernel.Certs
