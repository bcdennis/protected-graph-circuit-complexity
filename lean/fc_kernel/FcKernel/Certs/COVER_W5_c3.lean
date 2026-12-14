import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5_c0
import FcKernel.Certs.COVER_W5_c1
import FcKernel.Certs.COVER_W5_c2

namespace FcKernel.Certs

theorem s_COVER_W5_750 : FcLB (evalCNF [[1, 2], [1, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_751 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_752 : FcLB (evalCNF [[1, 2], [2, 4], [4, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_753 : FcLB (evalCNF [[1, 9], [4, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_754 : FcLB (evalCNF [[5], [1, 9], [7, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_507

theorem s_COVER_W5_755 : FcLB (evalCNF [[2], [5], [1, 9], [7, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_754

theorem s_COVER_W5_756 : FcLB (evalCNF [[4, 5], [5, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_757 : FcLB (evalCNF [[9], [4, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_756

theorem s_COVER_W5_758 : FcLB (evalCNF [[2], [9], [4, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_757

theorem s_COVER_W5_759 : FcLB (evalCNF [[1, 2], [1, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_760 : FcLB (evalCNF [[4], [1, 2], [1, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_759

theorem s_COVER_W5_761 : FcLB (evalCNF [[4], [7], [1, 2], [1, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_760

theorem s_COVER_W5_762 : FcLB (evalCNF [[2, 4], [4, 5]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_763 : FcLB (evalCNF [[1], [2, 4], [4, 5]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_762

theorem s_COVER_W5_764 : FcLB (evalCNF [[1], [7], [2, 4], [4, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_763

theorem s_COVER_W5_765 : FcLB (evalCNF [[1, 2], [2, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_766 : FcLB (evalCNF [[5], [1, 2], [2, 4]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_765

theorem s_COVER_W5_767 : FcLB (evalCNF [[5], [9], [1, 2], [2, 4]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_766

theorem s_COVER_W5_768 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 false = [[2], [9], [4, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [4, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 true = [[2, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 false = [[1], [4], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 true = [[1, 9], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 false = [[2], [5], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 true = [[1, 2], [1, 9], [5, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 false = [[4], [7], [1, 2], [1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 true = [[1, 2], [1, 9], [2, 4], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [1, 2], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [1, 2], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 true = [[1, 2], [1, 9], [2, 4], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 false = [[1], [7], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 true = [[1, 2], [2, 4], [4, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 4], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_769 : FcLB (evalCNF [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_768

theorem s_COVER_W5_770 : FcLB (evalCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]]) 11 :=
  have hn : isNormCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 1 false = [[9], [2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 1 true = [[7, 9], [2, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_1 : isNormCNF [[7, 9], [2, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 2 false = [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 2 true = [[1, 9], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 3 false = [[1, 2], [1, 9], [4, 5], [7, 9], [2, 4, 6], [5, 6, 7]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [1, 9], [4, 5], [7, 9], [2, 4, 6], [5, 6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 3 true = [[1, 9], [7, 9], [2, 4, 6], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [7, 9], [2, 4, 6], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 4 false = [[1, 9], [2, 6], [3, 5], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hr1_4 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 4 true = [[1, 9], [7, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [7, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 5 false = [[1, 9], [3, 4], [6, 7], [7, 9], [1, 2, 3], [2, 4, 6]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [3, 4], [6, 7], [7, 9], [1, 2, 3], [2, 4, 6]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 5 true = [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 6 false = [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 6 true = [[1, 9], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 7 false = [[9], [5, 6], [1, 2, 3], [2, 4, 6], [3, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[9], [5, 6], [1, 2, 3], [2, 4, 6], [3, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 7 true = [[1, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 9 false = [[1], [7], [2, 4, 6], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4, 6], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] 9 true = [[1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_710) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_710) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_710)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_710) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_710) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_710) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_733) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_710) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_731) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_769) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_393) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km4 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_731) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_704)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_731) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km4 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_731) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_731) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_769) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_731)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_731) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km4 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_769) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_704)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km3 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_704) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_769) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_517)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_517) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km4 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_769) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km4 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_747) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_706) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_707)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_771 : FcLB (evalCNF [[4, 5], [2, 4, 6], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_422

theorem s_COVER_W5_772 : FcLB (evalCNF [[4, 5], [7, 9], [2, 4, 6], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_771

theorem s_COVER_W5_773 : FcLB (evalCNF [[4, 5], [7, 9], [5, 6, 7], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_772

theorem s_COVER_W5_774 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 false = [[2], [9], [4, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [4, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 true = [[2, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 false = [[1], [4], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 true = [[1, 9], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 false = [[2], [5], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 true = [[1, 2], [1, 9], [5, 7], [7, 9]] := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 false = [[4], [7], [1, 2], [1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 true = [[1, 2], [1, 9], [2, 4], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [1, 2], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [1, 2], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 true = [[1, 2], [1, 9], [2, 4], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 false = [[1], [7], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 true = [[1, 2], [2, 4], [4, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 4], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_758 rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_748)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_755 rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_750)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_775 : FcLB (evalCNF [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_774

theorem s_COVER_W5_776 : FcLB (evalCNF [[1, 2], [7, 9], [0, 1, 9], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_640

theorem s_COVER_W5_777 : FcLB (evalCNF [[4, 5], [5, 6, 7], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_423

theorem s_COVER_W5_778 : FcLB (evalCNF [[1, 2], [4, 5], [5, 6, 7], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_777

theorem s_COVER_W5_779 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_639

theorem s_COVER_W5_780 : FcLB (evalCNF [[1, 2], [4, 5], [0, 1, 9], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_779

theorem s_COVER_W5_781 : FcLB (evalCNF [[1, 2], [1, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_782 : FcLB (evalCNF [[7], [1, 2], [1, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_781

theorem s_COVER_W5_783 : FcLB (evalCNF [[4], [7], [1, 2], [1, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_782

theorem s_COVER_W5_784 : FcLB (evalCNF [[1], [5, 7], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_206

theorem s_COVER_W5_785 : FcLB (evalCNF [[1], [4], [5, 7], [7, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_784

theorem s_COVER_W5_786 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 false = [[2], [9], [4, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [4, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 true = [[2, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 false = [[1], [4], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 true = [[1, 9], [4, 5], [5, 7], [7, 9]] := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 false = [[2], [5], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 true = [[1, 2], [1, 9], [5, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 false = [[4], [7], [1, 2], [1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 true = [[1, 2], [1, 9], [2, 4], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [1, 2], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [1, 2], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 true = [[1, 2], [1, 9], [2, 4], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 false = [[1], [7], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 true = [[1, 2], [2, 4], [4, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 4], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_787 : FcLB (evalCNF [[1, 2], [1, 9], [4, 5], [7, 9], [2, 4, 6], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_786

theorem s_COVER_W5_788 : FcLB (evalCNF [[1, 9], [4, 5], [7, 9], [5, 6, 7]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_789 : FcLB (evalCNF [[4, 5], [7, 9], [0, 1, 9], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_788

theorem s_COVER_W5_790 : FcLB (evalCNF [[4, 5], [5, 6], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_305

theorem s_COVER_W5_791 : FcLB (evalCNF [[1, 2], [4, 5], [5, 6], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_790

theorem s_COVER_W5_792 : FcLB (evalCNF [[9], [1, 2], [4, 5], [5, 6], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_791

theorem s_COVER_W5_793 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4, 6]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_574

theorem s_COVER_W5_794 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4, 6]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_793

theorem s_COVER_W5_795 : FcLB (evalCNF [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4, 6]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_794

theorem s_COVER_W5_796 : FcLB (evalCNF [[1, 2], [7, 9], [0, 1, 9], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_555

theorem s_COVER_W5_797 : FcLB (evalCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]]) 11 :=
  have hn : isNormCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 0 false = [[1, 2], [1, 9], [4, 5], [7, 9], [2, 4, 6], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [4, 5], [7, 9], [2, 4, 6], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 0 true = [[1, 2], [4, 5], [7, 9], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [4, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 1 false = [[2], [0, 9], [4, 5], [7, 9], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [4, 5], [7, 9], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 1 true = [[4, 5], [7, 9], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [7, 9], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 2 false = [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hr1_2 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 2 true = [[4, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[4, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 4 false = [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]] := rfl
  have hn0_4 : isNormCNF [[5], [1, 2], [7, 9], [0, 1, 9], [0, 2, 6]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 4 true = [[1, 2], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 5 false = [[4], [1, 2], [6, 7], [7, 9], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [1, 2], [6, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 5 true = [[1, 2], [7, 9], [0, 1, 9], [0, 2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [7, 9], [0, 1, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 6 false = [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] := rfl
  have hn0_6 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 6 true = [[1, 2], [4, 5], [7, 9], [0, 1, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 7 false = [[9], [1, 2], [4, 5], [5, 6], [0, 2, 4, 6]] := rfl
  have hn0_7 : isNormCNF [[9], [1, 2], [4, 5], [5, 6], [0, 2, 4, 6]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 7 true = [[1, 2], [4, 5], [0, 1, 9], [0, 2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [4, 5], [0, 1, 9], [0, 2, 4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 9 false = [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4, 6]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] 9 true = [[1, 2], [4, 5], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km3 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_787)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_787)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_787)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_787) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_795) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_778)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km6 hn hn0_1 hr0_1 hr1_2 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_789 rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km6 hn hn0_1 hr0_1 hr1_4 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_796 rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_773)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_556 rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_773) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_780) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_773) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_773)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_795) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_778) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_773) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_773)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km5 hn hn1_4 hr1_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_789 rfl (le_of_ble rfl) s_COVER_W5_425)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km5 hn hn0_5 hr1_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_789 rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_795) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_778)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km6 hn hn1_4 hr1_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_556 rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_641) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_795) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_778)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_780) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_795) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_778) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_776) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_776)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_780)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_775) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_795) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_778)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_792) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_780) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_780)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_798 : FcLB (evalCNF [[0, 1], [0, 2, 4], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_630

theorem s_COVER_W5_799 : FcLB (evalCNF [[0, 1, 9], [0, 2, 4], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_798

theorem s_COVER_W5_800 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_799

theorem s_COVER_W5_801 : FcLB (evalCNF [[1], [3, 4]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_244

theorem s_COVER_W5_802 : FcLB (evalCNF [[0, 1], [3, 4]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_801

theorem s_COVER_W5_803 : FcLB (evalCNF [[0, 1], [1, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_804 : FcLB (evalCNF [[0, 1], [1, 2, 3]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_803

theorem s_COVER_W5_805 : FcLB (evalCNF [[1], [2, 4], [3, 4]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_4

theorem s_COVER_W5_806 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3], [3, 4]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_807 : FcLB (evalCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]]) 6 :=
  have hn : isNormCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 false = [[1], [2, 4], [3, 4]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 0 true = [[3, 4], [1, 2, 3]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 false = [[0], [2, 3], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 1 true = [[3, 4], [0, 2, 4]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [0, 2, 4]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 false = [[0, 1], [0, 4], [1, 3], [3, 4]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [0, 4], [1, 3], [3, 4]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 2 true = [[0, 1], [3, 4]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 4]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 false = [[4], [0, 1], [1, 2]] := rfl
  have hn0_3 : isNormCNF [[4], [0, 1], [1, 2]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 3 true = [[0, 1], [0, 2, 4]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 false = [[3], [0, 1], [0, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 1], [0, 2]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [3, 4], [0, 2, 4], [1, 2, 3]] 4 true = [[0, 1], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_805) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_7) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_7)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_494) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_5) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_806) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_806) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_802) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_802)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_804) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_804)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_804) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_491) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_804)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_808 : FcLB (evalCNF [[0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_807 s_COVER_W5_798

theorem s_COVER_W5_809 : FcLB (evalCNF [[0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_808

theorem s_COVER_W5_810 : FcLB (evalCNF [[0, 2, 4], [1, 2, 3], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_497

theorem s_COVER_W5_811 : FcLB (evalCNF [[5, 7], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_810

theorem s_COVER_W5_812 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 false = [[2], [9], [4, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [4, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 true = [[2, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 false = [[1], [4], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 true = [[1, 9], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 false = [[2], [5], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 true = [[1, 2], [1, 9], [5, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 false = [[4], [7], [1, 2], [1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 true = [[1, 2], [1, 9], [2, 4], [7, 9]] := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [1, 2], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [1, 2], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 true = [[1, 2], [1, 9], [2, 4], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 false = [[1], [7], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 true = [[1, 2], [2, 4], [4, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 4], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_729 rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_714) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_714)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_785 rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_753) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_753)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_767 rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_750) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_783 rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_716) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_716)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_764 rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_751) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_752)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_813 : FcLB (evalCNF [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_812

theorem s_COVER_W5_814 : FcLB (evalCNF [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_28

theorem s_COVER_W5_815 : FcLB (evalCNF [[3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_549 s_COVER_W5_520

theorem s_COVER_W5_816 : FcLB (evalCNF [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_815

theorem s_COVER_W5_817 : FcLB (evalCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 false = [[2], [9], [4, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [4, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 1 true = [[2, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 false = [[1], [4], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 2 true = [[1, 9], [4, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 false = [[2], [5], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[2], [5], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 4 true = [[1, 2], [1, 9], [5, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 false = [[4], [7], [1, 2], [1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 5 true = [[1, 2], [1, 9], [2, 4], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [1, 2], [2, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [1, 2], [2, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 7 true = [[1, 2], [1, 9], [2, 4], [4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 4], [4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 false = [[1], [7], [2, 4], [4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [2, 4], [4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 4], [4, 5], [5, 7], [7, 9]] 9 true = [[1, 2], [2, 4], [4, 5], [5, 7]] := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_721 rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_748) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_723 rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_712)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_712) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_718 rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_713)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_713) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_761 rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_749)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_749) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_726 rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_711) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_715)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_818 : FcLB (evalCNF [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_817

theorem s_COVER_W5_819 : FcLB (evalCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 11 :=
  have hn : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 0 false = [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_0 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 0 true = [[5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 1 false = [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 1 true = [[5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 2 false = [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hr1_2 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 2 true = [[5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 3 false = [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] = true := rfl
  have hr1_3 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 3 true = [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] := rfl
  have hn1_3 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 4 false = [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr1_4 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 4 true = [[5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 5 false = [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn0_5 : isNormCNF [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 5 true = [[7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 7 false = [[5], [9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 7 true = [[0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 9 false = [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 9 true = [[5, 7], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km4 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_813)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km4 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km4 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km3 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km4 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km4 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_816) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_800) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_811) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_809) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_809)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_820 : FcLB (evalCNF [[7], [0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_29

theorem s_COVER_W5_821 : FcLB (evalCNF [[5, 6], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_746

theorem s_COVER_W5_822 : FcLB (evalCNF [[9], [5, 6], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_821

theorem s_COVER_W5_823 : FcLB (evalCNF [[7], [0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_29

theorem s_COVER_W5_824 : FcLB (evalCNF [[7], [0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_29

theorem s_COVER_W5_825 : FcLB (evalCNF [[9], [5, 6], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_821

theorem s_COVER_W5_826 : FcLB (evalCNF [[9], [5, 6], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_821

set_option maxHeartbeats 4000000 in
theorem s_COVER_W5_827 : FcLB (evalCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]]) 13 :=
  have hn : isNormCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_0 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 0 false = [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [7, 9], [1, 2, 3], [2, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 0 true = [[7, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[7, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 1 false = [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr1_1 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 1 true = [[7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_1 : isNormCNF [[7, 9], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_2 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 2 false = [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hr1_2 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 2 true = [[7, 9], [0, 1, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_2 : isNormCNF [[7, 9], [0, 1, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_3 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 3 false = [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [4, 5], [7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr1_3 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 3 true = [[7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[7, 9], [0, 1, 9], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 4 false = [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[3, 5], [7, 9], [0, 1, 9], [0, 2, 6], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 4 true = [[7, 9], [0, 1, 9], [1, 2, 3], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[7, 9], [0, 1, 9], [1, 2, 3], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 5 false = [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] := rfl
  have hn0_5 : isNormCNF [[3, 4], [6, 7], [7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] = true := rfl
  have hr1_5 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 5 true = [[7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[7, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 6 false = [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 6 true = [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 7 false = [[9], [5, 6], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]] := rfl
  have hn0_7 : isNormCNF [[9], [5, 6], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]] = true := rfl
  have hr1_7 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 7 true = [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 9 false = [[7], [0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[7, 9], [0, 1, 9], [1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] 9 true = [[1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[1, 2, 3], [3, 4, 5], [5, 6, 7], [0, 2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_770)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_770)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_819) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_770)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_822) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_770) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_823) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km4 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_819) (fg_km3 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_824) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_819) (fg_km3 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_481) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_823) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km4 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_819) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_797)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_797) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_823) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_819) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_686) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_820) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_819) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_557) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_823) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_825) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_823) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_823) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_194)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_826) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_30) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_30)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_828 : FcLB (evalCNF [[2], [8, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_90

theorem s_COVER_W5_829 : FcLB (evalCNF [[1, 2], [8, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_828

theorem s_COVER_W5_830 : FcLB (evalCNF [[0, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_831 : FcLB (evalCNF [[8, 9], [0, 2, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_830

theorem s_COVER_W5_832 : FcLB (evalCNF [[0, 9], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_833 : FcLB (evalCNF [[8, 9], [0, 1, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_832

theorem s_COVER_W5_834 : FcLB (evalCNF [[1, 2], [2, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_835 : FcLB (evalCNF [[1, 2], [0, 2, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_834

theorem s_COVER_W5_836 : FcLB (evalCNF [[2], [0, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_832

theorem s_COVER_W5_837 : FcLB (evalCNF [[1, 2], [1, 9], [2, 8], [8, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_838 : FcLB (evalCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]]) 6 :=
  have hn : isNormCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 false = [[1, 2], [1, 9], [2, 8], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 8], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 true = [[1, 2], [8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 false = [[2], [0, 9], [8, 9]] := rfl
  have hr1_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 true = [[8, 9], [0, 2, 8]] := rfl
  have hr0_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 false = [[1], [0, 8], [8, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [0, 8], [8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 true = [[8, 9], [0, 1, 9]] := rfl
  have hn1_2 : isNormCNF [[8, 9], [0, 1, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 false = [[9], [0, 2], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 2], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 true = [[1, 2], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 false = [[8], [0, 1], [1, 2]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [1, 2]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 true = [[1, 2], [0, 2, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [0, 2, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_837) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_837) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_829) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_829)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_835) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_835)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_836) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_154) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_835) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_151) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_835)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_839 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_561

theorem s_COVER_W5_840 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_839

theorem s_COVER_W5_841 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_838 s_COVER_W5_840

theorem s_COVER_W5_842 : FcLB (evalCNF [[1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_841

theorem s_COVER_W5_843 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_842

theorem s_COVER_W5_844 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8], [2, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_845 : FcLB (evalCNF [[4, 5], [4, 8], [5, 7]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_846 : FcLB (evalCNF [[4, 5], [5, 7], [2, 4, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_845

theorem s_COVER_W5_847 : FcLB (evalCNF [[4, 5], [5, 7], [2, 4, 8], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_844 s_COVER_W5_846

theorem s_COVER_W5_848 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8, 9], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_847

theorem s_COVER_W5_849 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_638

theorem s_COVER_W5_850 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_849

theorem s_COVER_W5_851 : FcLB (evalCNF [[1, 2], [4, 5], [0, 1, 9], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_850

theorem s_COVER_W5_852 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8], [2, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_853 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_852

theorem s_COVER_W5_854 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_839

theorem s_COVER_W5_855 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_854

theorem s_COVER_W5_856 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_857 : FcLB (evalCNF [[0], [4, 5], [5, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_856

theorem s_COVER_W5_858 : FcLB (evalCNF [[0, 1], [4, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_857

theorem s_COVER_W5_859 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_561

theorem s_COVER_W5_860 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_859

theorem s_COVER_W5_861 : FcLB (evalCNF [[0, 1], [1, 2], [7, 8], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_860

theorem s_COVER_W5_862 : FcLB (evalCNF [[2], [4, 5], [5, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_856

theorem s_COVER_W5_863 : FcLB (evalCNF [[1, 2], [4, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_862

theorem s_COVER_W5_864 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_25

theorem s_COVER_W5_865 : FcLB (evalCNF [[0, 1], [1, 2], [7, 8], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_864

theorem s_COVER_W5_866 : FcLB (evalCNF [[5], [0, 1], [1, 2], [7, 8], [0, 2, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_865

theorem s_COVER_W5_867 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_26

theorem s_COVER_W5_868 : FcLB (evalCNF [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_867

theorem s_COVER_W5_869 : FcLB (evalCNF [[0], [2], [4, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_862

theorem s_COVER_W5_870 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8], [0, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_871 : FcLB (evalCNF [[1], [4, 5], [5, 7], [7, 8], [0, 4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_870

theorem s_COVER_W5_872 : FcLB (evalCNF [[1], [4, 5], [5, 7], [7, 8], [2, 4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_844

theorem s_COVER_W5_873 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 0 false = [[1], [4, 5], [5, 7], [7, 8], [2, 4, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [4, 5], [5, 7], [7, 8], [2, 4, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 0 true = [[1, 2], [4, 5], [5, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 1 false = [[0], [2], [4, 5], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 1 true = [[4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 2 false = [[1], [4, 5], [5, 7], [7, 8], [0, 4, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [4, 5], [5, 7], [7, 8], [0, 4, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 2 true = [[0, 1], [4, 5], [5, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 4 false = [[5], [0, 1], [1, 2], [7, 8], [0, 2, 8]] := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 4 true = [[0, 1], [1, 2], [5, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 2], [5, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 5 false = [[4], [7], [0, 1], [1, 2]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [0, 1], [1, 2]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 5 true = [[0, 1], [1, 2], [7, 8], [0, 2, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 2], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 7 false = [[5], [8], [0, 1], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 7 true = [[0, 1], [1, 2], [4, 5], [0, 2, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 8 false = [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4]] := rfl
  have hn0_8 : isNormCNF [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 8 true = [[0, 1], [1, 2], [4, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_853) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_858) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_858)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_872) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_872) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_861) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_863) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_872) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_863) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_872) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_863)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_853) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_853) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_853) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_869) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_853)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_858) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_858)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_858) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_871) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_858)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_861)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km4 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_866) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_866)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_861) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_855)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_861) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_861)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_868) (fg_km3 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_855) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_855)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_874 : FcLB (evalCNF [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_841

theorem s_COVER_W5_875 : FcLB (evalCNF [[1, 2], [1, 9], [4, 5], [5, 7], [2, 4, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_786

theorem s_COVER_W5_876 : FcLB (evalCNF [[1], [8, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_50

theorem s_COVER_W5_877 : FcLB (evalCNF [[1, 2], [8, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_876

theorem s_COVER_W5_878 : FcLB (evalCNF [[1, 2], [0, 1, 9]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_781

theorem s_COVER_W5_879 : FcLB (evalCNF [[1], [0, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_830

theorem s_COVER_W5_880 : FcLB (evalCNF [[1, 2], [1, 9], [2, 8], [8, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_881 : FcLB (evalCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]]) 6 :=
  have hn : isNormCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 false = [[1, 2], [1, 9], [2, 8], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [2, 8], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 0 true = [[1, 2], [8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 false = [[2], [0, 9], [8, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 1 true = [[8, 9], [0, 2, 8]] := rfl
  have hn1_1 : isNormCNF [[8, 9], [0, 2, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 false = [[1], [0, 8], [8, 9]] := rfl
  have hr1_2 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 2 true = [[8, 9], [0, 1, 9]] := rfl
  have hr0_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 false = [[9], [0, 2], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 2], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 8 true = [[1, 2], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 false = [[8], [0, 1], [1, 2]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [1, 2]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 8]] 9 true = [[1, 2], [0, 2, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [0, 2, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_878) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_878)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_880) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_880) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_877) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_877)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_44) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_831) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_831)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_879) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_833) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_833)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_41) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_878) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_878)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_882 : FcLB (evalCNF [[1, 2], [8, 9], [0, 1, 9], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_881

theorem s_COVER_W5_883 : FcLB (evalCNF [[5], [1, 2], [8, 9], [0, 1, 9], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_882

theorem s_COVER_W5_884 : FcLB (evalCNF [[4, 5], [5, 7], [0, 4, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_845

theorem s_COVER_W5_885 : FcLB (evalCNF [[4, 5], [5, 7], [0, 4, 8], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_870 s_COVER_W5_884

theorem s_COVER_W5_886 : FcLB (evalCNF [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_885

theorem s_COVER_W5_887 : FcLB (evalCNF [[0, 9], [4, 5], [5, 7], [7, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_888 : FcLB (evalCNF [[2], [0, 9], [4, 5], [5, 7], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_887

theorem s_COVER_W5_889 : FcLB (evalCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 0 false = [[1, 2], [1, 9], [4, 5], [5, 7], [2, 4, 8], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 2], [1, 9], [4, 5], [5, 7], [2, 4, 8], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 0 true = [[1, 2], [4, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 1 false = [[2], [0, 9], [4, 5], [5, 7], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [4, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 1 true = [[4, 5], [5, 7], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [5, 7], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 2 false = [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 2 true = [[4, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[4, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 4 false = [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 4 true = [[1, 2], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 5 false = [[4], [7], [1, 2], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [1, 2], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 5 true = [[1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 7 false = [[5], [1, 2], [8, 9], [0, 1, 9], [0, 2, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 2], [8, 9], [0, 1, 9], [0, 2, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 7 true = [[1, 2], [4, 5], [0, 1, 9], [0, 2, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [4, 5], [0, 1, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 8 false = [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] := rfl
  have hn0_8 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 8 true = [[1, 2], [4, 5], [5, 7], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 9 false = [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] := rfl
  have hr1_9 : restrictCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] 9 true = [[1, 2], [4, 5], [5, 7], [0, 2, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [4, 5], [5, 7], [0, 2, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_848) (fg_km3 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_875)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km4 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_875) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km5 hn hn1_2 hr0_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_888 rfl (le_of_ble rfl) s_COVER_W5_848) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_848) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_848) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_848)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_848) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_848)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_848)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_874)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km4 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_886) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km3 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_842)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_874) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_842) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_842)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km4 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_842)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_883) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_851)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_873)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_890 : FcLB (evalCNF [[0, 9], [8, 9], [0, 4, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_115

theorem s_COVER_W5_891 : FcLB (evalCNF [[0, 9], [0, 4, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_890

theorem s_COVER_W5_892 : FcLB (evalCNF [[0, 1, 9], [0, 4, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_891

theorem s_COVER_W5_893 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_892

theorem s_COVER_W5_894 : FcLB (evalCNF [[0, 4], [1, 3], [3, 4], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_895 : FcLB (evalCNF [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_894 s_COVER_W5_472

theorem s_COVER_W5_896 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_895

theorem s_COVER_W5_897 : FcLB (evalCNF [[4, 5], [4, 8], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_898 : FcLB (evalCNF [[4, 8], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_899 : FcLB (evalCNF [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_897 s_COVER_W5_898

theorem s_COVER_W5_900 : FcLB (evalCNF [[5, 7], [0, 4, 8], [3, 4, 5], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_899

theorem s_COVER_W5_901 : FcLB (evalCNF [[1, 3], [0, 1, 9], [0, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_895

theorem s_COVER_W5_902 : FcLB (evalCNF [[0, 9], [8, 9], [0, 4, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_55

theorem s_COVER_W5_903 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_902

theorem s_COVER_W5_904 : FcLB (evalCNF [[0, 1, 9], [0, 4, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_903

theorem s_COVER_W5_905 : FcLB (evalCNF [[5, 7], [0, 1, 9], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_904

theorem s_COVER_W5_906 : FcLB (evalCNF [[1, 3], [1, 9], [4, 8], [7, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_907 : FcLB (evalCNF [[4, 5], [4, 8], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_908 : FcLB (evalCNF [[4, 8], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_909 : FcLB (evalCNF [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_907 s_COVER_W5_908

theorem s_COVER_W5_910 : FcLB (evalCNF [[1, 3], [1, 9], [5, 7], [7, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_911 : FcLB (evalCNF [[1, 3], [1, 9], [4, 8], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_912 : FcLB (evalCNF [[1, 9], [4, 8], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_913 : FcLB (evalCNF [[1, 9], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_914 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_89

theorem s_COVER_W5_915 : FcLB (evalCNF [[9], [4, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_914

theorem s_COVER_W5_916 : FcLB (evalCNF [[1, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_915

theorem s_COVER_W5_917 : FcLB (evalCNF [[7], [1, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_916

theorem s_COVER_W5_918 : FcLB (evalCNF [[9], [5, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_458

theorem s_COVER_W5_919 : FcLB (evalCNF [[1, 9], [5, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_918

theorem s_COVER_W5_920 : FcLB (evalCNF [[8], [1, 9], [5, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_919

theorem s_COVER_W5_921 : FcLB (evalCNF [[1, 9]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_49

theorem s_COVER_W5_922 : FcLB (evalCNF [[8], [1, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_921

theorem s_COVER_W5_923 : FcLB (evalCNF [[7], [8], [1, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_922

theorem s_COVER_W5_924 : FcLB (evalCNF [[1, 9], [4, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_912 s_COVER_W5_913 s_COVER_W5_917 s_COVER_W5_920 s_COVER_W5_923

theorem s_COVER_W5_925 : FcLB (evalCNF [[1, 3], [1, 9], [5, 7], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_926 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_927 : FcLB (evalCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_926

theorem s_COVER_W5_928 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_929 : FcLB (evalCNF [[7], [1, 3], [1, 9], [3, 4], [4, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_928

theorem s_COVER_W5_930 : FcLB (evalCNF [[1], [4, 5], [4, 8], [5, 7], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_897

theorem s_COVER_W5_931 : FcLB (evalCNF [[1, 3], [1, 9], [4, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_932 : FcLB (evalCNF [[5], [1, 3], [1, 9], [4, 8], [8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_931

theorem s_COVER_W5_933 : FcLB (evalCNF [[4, 8], [5, 7], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_934 : FcLB (evalCNF [[1, 3]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_183

theorem s_COVER_W5_935 : FcLB (evalCNF [[5], [1, 3]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_934

theorem s_COVER_W5_936 : FcLB (evalCNF [[1, 3], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_935

theorem s_COVER_W5_937 : FcLB (evalCNF [[4], [1, 3], [5, 7]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_936

theorem s_COVER_W5_938 : FcLB (evalCNF [[5], [4, 8]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_914

theorem s_COVER_W5_939 : FcLB (evalCNF [[4, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_938

theorem s_COVER_W5_940 : FcLB (evalCNF [[3], [4, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_939

theorem s_COVER_W5_941 : FcLB (evalCNF [[3], [5, 7]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_458

theorem s_COVER_W5_942 : FcLB (evalCNF [[3], [4], [5, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_941

theorem s_COVER_W5_943 : FcLB (evalCNF [[1, 3], [4, 8], [5, 7], [3, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_450 s_COVER_W5_933 s_COVER_W5_937 s_COVER_W5_940 s_COVER_W5_942

theorem s_COVER_W5_944 : FcLB (evalCNF [[4, 8], [5, 7], [7, 8], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_945 : FcLB (evalCNF [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_944

theorem s_COVER_W5_946 : FcLB (evalCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 9 :=
  have hn : isNormCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 1 false = [[3], [9], [4, 8], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 8], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 1 true = [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 3 false = [[1], [4, 5], [4, 8], [5, 7], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [4, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 3 true = [[1, 9], [4, 8], [5, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 4 false = [[8], [1, 3], [1, 9], [3, 5], [5, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 4 true = [[1, 3], [1, 9], [5, 7], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 5 false = [[7], [1, 3], [1, 9], [3, 4], [4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [1, 3], [1, 9], [3, 4], [4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 5 true = [[1, 3], [1, 9], [4, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [4, 8], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 7 false = [[5], [1, 3], [1, 9], [4, 8], [8, 9]] := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 7 true = [[1, 3], [1, 9], [4, 8], [3, 4, 5]] := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 8 false = [[4], [1, 3], [1, 9], [5, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 8 true = [[1, 3], [1, 9], [5, 7], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [5, 7], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 9 false = [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 9 true = [[1, 3], [4, 8], [5, 7], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [4, 8], [5, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_930) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_924) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_909) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_909)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_909) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_909)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_909) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_909)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_909) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_909)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_945) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_943) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_909) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_909)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_930) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_930) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_924) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_924)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_464) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_947 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_948 : FcLB (evalCNF [[0, 8], [3, 5], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_949 : FcLB (evalCNF [[1, 3], [3, 5], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_950 : FcLB (evalCNF [[0, 1], [0, 8], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_951 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_952 : FcLB (evalCNF [[0, 1], [1, 3], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_953 : FcLB (evalCNF [[1], [3, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_212

theorem s_COVER_W5_954 : FcLB (evalCNF [[1], [8], [3, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_953

theorem s_COVER_W5_955 : FcLB (evalCNF [[5], [0, 1], [1, 3]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_803

theorem s_COVER_W5_956 : FcLB (evalCNF [[5], [8], [0, 1], [1, 3]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_955

theorem s_COVER_W5_957 : FcLB (evalCNF [[5, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_958 : FcLB (evalCNF [[0], [5, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_957

theorem s_COVER_W5_959 : FcLB (evalCNF [[0], [3], [5, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_958

theorem s_COVER_W5_960 : FcLB (evalCNF [[0, 1], [0, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_961 : FcLB (evalCNF [[7], [0, 1], [0, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_960

theorem s_COVER_W5_962 : FcLB (evalCNF [[3], [7], [0, 1], [0, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_961

theorem s_COVER_W5_963 : FcLB (evalCNF [[0, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_964 : FcLB (evalCNF [[1], [0, 8], [7, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_963

theorem s_COVER_W5_965 : FcLB (evalCNF [[1], [5], [0, 8], [7, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_964

theorem s_COVER_W5_966 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 false = [[1], [8], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 true = [[1, 3], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 false = [[0], [3], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 true = [[0, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 false = [[1], [5], [0, 8], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 8], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 true = [[0, 1], [0, 8], [5, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [5, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 false = [[3], [7], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 true = [[0, 1], [0, 8], [1, 3], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 3], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 false = [[5], [8], [0, 1], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 true = [[0, 1], [0, 8], [1, 3], [3, 5]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 false = [[0], [7], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[0], [7], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 true = [[0, 1], [1, 3], [3, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_967 : FcLB (evalCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_966

theorem s_COVER_W5_968 : FcLB (evalCNF [[1, 3], [5, 7], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_969 : FcLB (evalCNF [[1, 3], [4, 8], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_970 : FcLB (evalCNF [[1, 3], [5, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_941

theorem s_COVER_W5_971 : FcLB (evalCNF [[4], [1, 3], [5, 7]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_970

theorem s_COVER_W5_972 : FcLB (evalCNF [[3], [4, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_914

theorem s_COVER_W5_973 : FcLB (evalCNF [[1, 3], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_972

theorem s_COVER_W5_974 : FcLB (evalCNF [[5], [1, 3], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_973

theorem s_COVER_W5_975 : FcLB (evalCNF [[4], [5], [1, 3]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_935

theorem s_COVER_W5_976 : FcLB (evalCNF [[1, 3], [4, 8], [5, 7], [3, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_968 s_COVER_W5_969 s_COVER_W5_971 s_COVER_W5_974 s_COVER_W5_975

theorem s_COVER_W5_977 : FcLB (evalCNF [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_976

theorem s_COVER_W5_978 : FcLB (evalCNF [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_976

theorem s_COVER_W5_979 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_856

theorem s_COVER_W5_980 : FcLB (evalCNF [[4, 5], [5, 7], [0, 4, 8], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_897 s_COVER_W5_979

theorem s_COVER_W5_981 : FcLB (evalCNF [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_980

theorem s_COVER_W5_982 : FcLB (evalCNF [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_980

theorem s_COVER_W5_983 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 4, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_95

theorem s_COVER_W5_984 : FcLB (evalCNF [[1, 3], [8, 9], [0, 1, 9], [0, 4, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_983

theorem s_COVER_W5_985 : FcLB (evalCNF [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_984

theorem s_COVER_W5_986 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_987 : FcLB (evalCNF [[1, 3], [3, 4], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_986

theorem s_COVER_W5_988 : FcLB (evalCNF [[1, 3], [3, 4], [0, 1, 9], [0, 4, 8]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_894 s_COVER_W5_987

theorem s_COVER_W5_989 : FcLB (evalCNF [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_988

theorem s_COVER_W5_990 : FcLB (evalCNF [[0, 8], [0, 9], [8, 9]]) 4 :=
  have hn : isNormCNF [[0, 8], [0, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 false = [[8], [9]] := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [8, 9]] 0 true = [[8, 9]] := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 false = [[0], [9]] := rfl
  have hn0_8 : isNormCNF [[0], [9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [8, 9]] 8 true = [[0, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 false = [[0], [8]] := rfl
  have hn0_9 : isNormCNF [[0], [8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [8, 9]] 9 true = [[0, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8]] = true := rfl
  cnf_first_gate (vs := [0, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_93) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_93) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_90) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_90)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_93) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_93) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_90) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_90)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_91) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_91) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_88) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_88)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_991 : FcLB (evalCNF [[0, 8], [0, 9], [7, 8, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_990

theorem s_COVER_W5_992 : FcLB (evalCNF [[0, 9], [0, 4, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_991

theorem s_COVER_W5_993 : FcLB (evalCNF [[0, 9], [5, 7], [0, 4, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_992

theorem s_COVER_W5_994 : FcLB (evalCNF [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_993

theorem s_COVER_W5_995 : FcLB (evalCNF [[0, 8], [3, 5], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_996 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_997 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_998 : FcLB (evalCNF [[1, 3], [3, 5], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_999 : FcLB (evalCNF [[5, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

end FcKernel.Certs
