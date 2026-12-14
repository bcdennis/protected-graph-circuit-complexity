import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0
import FcKernel.Certs.W5_rim_p_c1
import FcKernel.Certs.W5_rim_p_c2

namespace FcKernel.Certs

theorem s_W5_rim_p_750 : FcLB (evalCNF [[6, 14], [9, 10], [5, 12, 14], [6, 9, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_749

theorem s_W5_rim_p_751 : FcLB (evalCNF [[6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_750

theorem s_W5_rim_p_752 : FcLB (evalCNF [[9, 10], [1, 6, 14], [5, 12, 14], [6, 9, 11], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_750

theorem s_W5_rim_p_753 : FcLB (evalCNF [[6], [12], [9, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_410

theorem s_W5_rim_p_754 : FcLB (evalCNF [[9], [10, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_248

theorem s_W5_rim_p_755 : FcLB (evalCNF [[9], [14], [10, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_754

theorem s_W5_rim_p_756 : FcLB (evalCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]]) 7 :=
  have hn : isNormCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 false = [[9], [14], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[9], [14], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 6 true = [[9, 10], [10, 12], [12, 14]] := rfl
  have hr0_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 false = [[6], [10], [12, 14]] := rfl
  have hn0_9 : isNormCNF [[6], [10], [12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 9 true = [[6, 14], [10, 12], [12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 false = [[9], [12], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [12], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 10 true = [[6, 9], [6, 14], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9], [6, 14], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 9]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 9]] = true := rfl
  have hr1_12 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 12 true = [[6, 9], [6, 14], [9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 9], [6, 14], [9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [9, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 9], [6, 14], [9, 10], [10, 12], [12, 14]] 14 true = [[6, 9], [9, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 9], [9, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_755 rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_531)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_755 rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_531)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_755 rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_531)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_755 rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_531) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_531)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_657 rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_660 rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_753 rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_530) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_657 rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_655)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_657 rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_655) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_753 rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_654) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_656)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_757 : FcLB (evalCNF [[6, 14], [9, 10], [12, 14], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_756

theorem s_W5_rim_p_758 : FcLB (evalCNF [[9, 10], [12, 14], [1, 6, 14], [6, 9, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_757

theorem s_W5_rim_p_759 : FcLB (evalCNF [[12, 14], [1, 6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_758

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_760 : FcLB (evalCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 12 :=
  have hn : isNormCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 false = [[6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hr1_1 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 true = [[5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 5 false = [[12, 14], [1, 6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_5 : isNormCNF [[12, 14], [1, 6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 5 true = [[1, 6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 false = [[1, 14], [9, 11], [5, 12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1, 14], [9, 11], [5, 12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 true = [[5, 12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 false = [[9, 10], [1, 6, 14], [5, 12, 14], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[9, 10], [1, 6, 14], [5, 12, 14], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 true = [[1, 6, 14], [5, 12, 14], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 false = [[6, 11], [8, 10], [1, 6, 14], [5, 12, 14], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[6, 11], [8, 10], [1, 6, 14], [5, 12, 14], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 true = [[1, 6, 14], [5, 12, 14], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6, 14], [5, 12, 14], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 false = [[8, 9], [11, 12], [1, 6, 14], [5, 12, 14], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[8, 9], [11, 12], [1, 6, 14], [5, 12, 14], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 true = [[1, 6, 14], [5, 12, 14], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 false = [[6, 9], [10, 12], [1, 6, 14], [5, 12, 14], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[6, 9], [10, 12], [1, 6, 14], [5, 12, 14], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 true = [[1, 6, 14], [5, 12, 14], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6, 14], [5, 12, 14], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 false = [[5, 14], [10, 11], [1, 6, 14], [6, 9, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[5, 14], [10, 11], [1, 6, 14], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 true = [[1, 6, 14], [6, 9, 11], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[1, 6, 14], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 14 false = [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 14 true = [[6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_751) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_748) (fg_km4 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_759) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_688) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_746) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_746)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_682) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_653)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_653) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_653)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_746) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_682)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_746) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_746) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_746)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_746) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_746)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_752) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_746) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_746)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_682) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_648)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_682) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_682) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_682) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_682) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_682)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_648)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_648) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_648)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_664) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_664)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_630) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_742) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_630)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_761 : FcLB (evalCNF [[2, 8], [1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_760

theorem s_W5_rim_p_762 : FcLB (evalCNF [[5, 12], [6, 11], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_763 : FcLB (evalCNF [[5, 12], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_764 : FcLB (evalCNF [[12], [6, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_706

theorem s_W5_rim_p_765 : FcLB (evalCNF [[5, 12], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_764

theorem s_W5_rim_p_766 : FcLB (evalCNF [[10], [5, 12], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_765

theorem s_W5_rim_p_767 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_169

theorem s_W5_rim_p_768 : FcLB (evalCNF [[12], [8, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_767

theorem s_W5_rim_p_769 : FcLB (evalCNF [[5, 12], [8, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_768

theorem s_W5_rim_p_770 : FcLB (evalCNF [[11], [5, 12], [8, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_769

theorem s_W5_rim_p_771 : FcLB (evalCNF [[5, 12]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_116

theorem s_W5_rim_p_772 : FcLB (evalCNF [[11], [5, 12]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_771

theorem s_W5_rim_p_773 : FcLB (evalCNF [[10], [11], [5, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_772

theorem s_W5_rim_p_774 : FcLB (evalCNF [[5, 12], [6, 11], [8, 10], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_762 s_W5_rim_p_763 s_W5_rim_p_766 s_W5_rim_p_770 s_W5_rim_p_773

theorem s_W5_rim_p_775 : FcLB (evalCNF [[1, 6], [5, 12], [6, 11], [8, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_774

theorem s_W5_rim_p_776 : FcLB (evalCNF [[11, 12], [5, 12, 13], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_303

theorem s_W5_rim_p_777 : FcLB (evalCNF [[1, 6], [11, 12], [5, 12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_776

theorem s_W5_rim_p_778 : FcLB (evalCNF [[8], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_777

theorem s_W5_rim_p_779 : FcLB (evalCNF [[5, 13], [10, 11], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_780 : FcLB (evalCNF [[1, 6], [5, 13], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_781 : FcLB (evalCNF [[5, 13], [10, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_175

theorem s_W5_rim_p_782 : FcLB (evalCNF [[6], [5, 13], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_781

theorem s_W5_rim_p_783 : FcLB (evalCNF [[13], [1, 6]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_784 : FcLB (evalCNF [[1, 6], [5, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_783

theorem s_W5_rim_p_785 : FcLB (evalCNF [[11], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_784

theorem s_W5_rim_p_786 : FcLB (evalCNF [[11], [5, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_585

theorem s_W5_rim_p_787 : FcLB (evalCNF [[6], [11], [5, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_786

theorem s_W5_rim_p_788 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11], [6, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_779 s_W5_rim_p_780 s_W5_rim_p_782 s_W5_rim_p_785 s_W5_rim_p_787

theorem s_W5_rim_p_789 : FcLB (evalCNF [[1, 6], [5, 13], [8, 10], [10, 11], [6, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_788

theorem s_W5_rim_p_790 : FcLB (evalCNF [[8, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_791 : FcLB (evalCNF [[6], [8, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_790

theorem s_W5_rim_p_792 : FcLB (evalCNF [[6, 13], [8, 10], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_793 : FcLB (evalCNF [[1, 6], [6, 13], [8, 10], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_791 s_W5_rim_p_792

theorem s_W5_rim_p_794 : FcLB (evalCNF [[1, 6], [6, 13], [8, 10], [10, 12], [5, 12, 13]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_793

theorem s_W5_rim_p_795 : FcLB (evalCNF [[11, 12], [11, 13], [5, 12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_201

theorem s_W5_rim_p_796 : FcLB (evalCNF [[11, 13], [5, 12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_795

theorem s_W5_rim_p_797 : FcLB (evalCNF [[5, 12, 13], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_796

theorem s_W5_rim_p_798 : FcLB (evalCNF [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_797

theorem s_W5_rim_p_799 : FcLB (evalCNF [[11, 12], [11, 13], [5, 12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_340

theorem s_W5_rim_p_800 : FcLB (evalCNF [[11, 12], [5, 12, 13], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_799

theorem s_W5_rim_p_801 : FcLB (evalCNF [[5, 12, 13], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_800

theorem s_W5_rim_p_802 : FcLB (evalCNF [[8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_801

theorem s_W5_rim_p_803 : FcLB (evalCNF [[1, 6], [8, 10], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_804 : FcLB (evalCNF [[11, 13], [5, 12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_188

theorem s_W5_rim_p_805 : FcLB (evalCNF [[8, 10], [11, 13], [5, 12, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_804

theorem s_W5_rim_p_806 : FcLB (evalCNF [[1], [8, 10], [11, 13], [5, 12, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_805

theorem s_W5_rim_p_807 : FcLB (evalCNF [[12, 13], [6, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_317

theorem s_W5_rim_p_808 : FcLB (evalCNF [[1, 6], [12, 13], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_807

theorem s_W5_rim_p_809 : FcLB (evalCNF [[1, 6], [8, 10], [12, 13], [6, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_808

theorem s_W5_rim_p_810 : FcLB (evalCNF [[8, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_811 : FcLB (evalCNF [[8, 10], [5, 12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_810

theorem s_W5_rim_p_812 : FcLB (evalCNF [[6], [8, 10], [5, 12, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_811

theorem s_W5_rim_p_813 : FcLB (evalCNF [[1, 6], [12, 13], [6, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_814 : FcLB (evalCNF [[1, 6], [5, 12, 13], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_813

theorem s_W5_rim_p_815 : FcLB (evalCNF [[10], [1, 6], [5, 12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_814

theorem s_W5_rim_p_816 : FcLB (evalCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 1 false = [[6], [8, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [8, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 1 true = [[8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 5 false = [[1, 6], [8, 10], [12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [8, 10], [12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 5 true = [[1, 6], [8, 10], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [8, 10], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 6 false = [[1], [8, 10], [11, 13], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [8, 10], [11, 13], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 6 true = [[8, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[8, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 8 false = [[10], [1, 6], [5, 12, 13], [6, 11, 13]] := rfl
  have hn0_8 : isNormCNF [[10], [1, 6], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 8 true = [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 10 false = [[8], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 10 true = [[1, 6], [5, 12, 13], [6, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 11 false = [[1, 6], [6, 13], [8, 10], [10, 12], [5, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [6, 13], [8, 10], [10, 12], [5, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 11 true = [[1, 6], [8, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [8, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 12 false = [[1, 6], [5, 13], [8, 10], [10, 11], [6, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 6], [5, 13], [8, 10], [10, 11], [6, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 12 true = [[1, 6], [8, 10], [6, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [8, 10], [6, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 13 false = [[1, 6], [5, 12], [6, 11], [8, 10], [10, 11, 12]] := rfl
  have hr1_13 : restrictCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 13 true = [[1, 6], [8, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [8, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_802) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_802) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_802)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_802) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_802)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_802)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_802)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_812) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_802)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_809) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_809) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_809) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_809) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_809) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_778)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_806) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_794)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_778) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_794)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_794) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_789) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_775)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_817 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11], [8, 9, 10], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_591

theorem s_W5_rim_p_818 : FcLB (evalCNF [[5, 12], [9, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_819 : FcLB (evalCNF [[6], [5, 12], [9, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_818

theorem s_W5_rim_p_820 : FcLB (evalCNF [[5, 12], [6, 9], [9, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_821 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9], [9, 10], [10, 12]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_819 s_W5_rim_p_820

theorem s_W5_rim_p_822 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9], [10, 12], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_821

theorem s_W5_rim_p_823 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_824 : FcLB (evalCNF [[9, 10], [6, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_569

theorem s_W5_rim_p_825 : FcLB (evalCNF [[1, 6], [9, 10], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_824

theorem s_W5_rim_p_826 : FcLB (evalCNF [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_825

theorem s_W5_rim_p_827 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 false = [[6], [5, 12], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [5, 12], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 true = [[5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 5 false = [[12], [1, 6], [6, 9, 11], [8, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[12], [1, 6], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 5 true = [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 false = [[1], [5, 12], [9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [5, 12], [9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 true = [[5, 12], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 12], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 false = [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 true = [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 false = [[1, 6], [5, 12], [6, 11], [8, 10], [10, 11, 12]] := rfl
  have hr1_9 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 true = [[1, 6], [5, 12], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 12], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 false = [[1, 6], [5, 12], [8, 9], [11, 12], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 6], [5, 12], [8, 9], [11, 12], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 true = [[1, 6], [5, 12], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 false = [[1, 6], [5, 12], [6, 9], [10, 12], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [5, 12], [6, 9], [10, 12], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 true = [[1, 6], [5, 12], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 12], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 false = [[5], [1, 6], [10, 11], [6, 9, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[5], [1, 6], [10, 11], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 true = [[1, 6], [6, 9, 11], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [6, 9, 11], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 8, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_741) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_727) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_727)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_728)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_738) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_728) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_728)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_823)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_703) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_823)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_823)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_717) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_717)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_822)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_700) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_700)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_822) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_732) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_822)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_828 : FcLB (evalCNF [[11, 12], [12, 13], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_159

theorem s_W5_rim_p_829 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_828

theorem s_W5_rim_p_830 : FcLB (evalCNF [[1], [8, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_829

theorem s_W5_rim_p_831 : FcLB (evalCNF [[1, 6], [8, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_832 : FcLB (evalCNF [[1, 6], [8, 9], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_831

theorem s_W5_rim_p_833 : FcLB (evalCNF [[1, 6], [11, 12], [12, 13], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_317

theorem s_W5_rim_p_834 : FcLB (evalCNF [[8], [1, 6], [11, 12], [12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_833

theorem s_W5_rim_p_835 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_169

theorem s_W5_rim_p_836 : FcLB (evalCNF [[1], [8, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_835

theorem s_W5_rim_p_837 : FcLB (evalCNF [[1, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_836

theorem s_W5_rim_p_838 : FcLB (evalCNF [[12], [1, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_837

theorem s_W5_rim_p_839 : FcLB (evalCNF [[1, 6], [8, 9], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_838

theorem s_W5_rim_p_840 : FcLB (evalCNF [[1, 6], [8, 9], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_841 : FcLB (evalCNF [[12], [1, 6], [8, 9], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_840

theorem s_W5_rim_p_842 : FcLB (evalCNF [[11, 12], [12, 13], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_398

theorem s_W5_rim_p_843 : FcLB (evalCNF [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_842

theorem s_W5_rim_p_844 : FcLB (evalCNF [[11, 12], [12, 13], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_303

theorem s_W5_rim_p_845 : FcLB (evalCNF [[8, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_844

theorem s_W5_rim_p_846 : FcLB (evalCNF [[1, 6], [8, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_638

theorem s_W5_rim_p_847 : FcLB (evalCNF [[13], [1, 6], [8, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_846

theorem s_W5_rim_p_848 : FcLB (evalCNF [[11], [13], [1, 6], [8, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_847

theorem s_W5_rim_p_849 : FcLB (evalCNF [[12], [1, 6], [8, 9], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_831

theorem s_W5_rim_p_850 : FcLB (evalCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 false = [[6], [8, 9], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [8, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 true = [[8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 false = [[1], [8, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [8, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 true = [[8, 9], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 8 false = [[9], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[9], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 8 true = [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 false = [[8], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[8], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 false = [[12], [1, 6], [8, 9], [6, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 true = [[1, 6], [8, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [8, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 false = [[11], [13], [1, 6], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 true = [[1, 6], [8, 9], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [8, 9], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 false = [[12], [1, 6], [8, 9], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 6], [8, 9], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [8, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 true = [[1, 6], [8, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [8, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_845)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_845)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_845)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_845)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_849) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_845) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_845)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km3 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_830) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_849) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_830)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km1_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_849) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_834)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_834) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_849) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_834)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_839 rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_841) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_849) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_839 rfl (le_of_ble rfl) s_W5_rim_p_841)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_849) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_848 rfl (le_of_ble rfl) s_W5_rim_p_832) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_832) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_832)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_851 : FcLB (evalCNF [[1, 6], [8, 9], [11, 12], [5, 12, 13], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_850

theorem s_W5_rim_p_852 : FcLB (evalCNF [[5, 12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_426

theorem s_W5_rim_p_853 : FcLB (evalCNF [[1], [5, 12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_852

theorem s_W5_rim_p_854 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_388

theorem s_W5_rim_p_855 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_854

theorem s_W5_rim_p_856 : FcLB (evalCNF [[9, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_857 : FcLB (evalCNF [[12, 13], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_856

theorem s_W5_rim_p_858 : FcLB (evalCNF [[13], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_412

theorem s_W5_rim_p_859 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_860 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  have hn : isNormCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 false = [[10], [11, 13], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 13], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 true = [[12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 false = [[9], [11, 12], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 true = [[12, 13], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[12, 13], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 false = [[9, 10], [9, 13], [10, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 true = [[9, 10], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 false = [[13], [9, 10], [10, 11]] := rfl
  have hr1_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 true = [[9, 10], [9, 11, 13]] := rfl
  have hr0_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 false = [[12], [9, 10], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [9, 10], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 true = [[9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_857) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_859) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_855) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_859) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_855)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_381) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_857) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_857)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_384) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_413)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_858) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_415) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_415)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_861 : FcLB (evalCNF [[12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_828

theorem s_W5_rim_p_862 : FcLB (evalCNF [[12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_860 s_W5_rim_p_861

theorem s_W5_rim_p_863 : FcLB (evalCNF [[12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_862

theorem s_W5_rim_p_864 : FcLB (evalCNF [[5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_863

theorem s_W5_rim_p_865 : FcLB (evalCNF [[5, 12, 13], [9, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_425

theorem s_W5_rim_p_866 : FcLB (evalCNF [[5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_865

theorem s_W5_rim_p_867 : FcLB (evalCNF [[1, 6], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_866

theorem s_W5_rim_p_868 : FcLB (evalCNF [[8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_473

theorem s_W5_rim_p_869 : FcLB (evalCNF [[1, 6], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_868

theorem s_W5_rim_p_870 : FcLB (evalCNF [[9, 13], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_871 : FcLB (evalCNF [[9, 13], [10, 12], [5, 12, 13], [8, 9, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_453 s_W5_rim_p_870

theorem s_W5_rim_p_872 : FcLB (evalCNF [[10, 12], [5, 12, 13], [6, 9, 13], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_871

theorem s_W5_rim_p_873 : FcLB (evalCNF [[1, 6], [10, 12], [5, 12, 13], [6, 9, 13], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_872

theorem s_W5_rim_p_874 : FcLB (evalCNF [[9], [12, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_192

theorem s_W5_rim_p_875 : FcLB (evalCNF [[9, 10], [12, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_874

theorem s_W5_rim_p_876 : FcLB (evalCNF [[9, 10], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_877 : FcLB (evalCNF [[9, 10], [9, 11, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_876

theorem s_W5_rim_p_878 : FcLB (evalCNF [[9], [11, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_121

theorem s_W5_rim_p_879 : FcLB (evalCNF [[9, 10], [9, 13], [10, 12], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_880 : FcLB (evalCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]]) 6 :=
  have hn : isNormCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 false = [[10], [11, 13], [12, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 13], [12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 9 true = [[12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 false = [[9], [11, 12], [12, 13]] := rfl
  have hr1_10 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 10 true = [[12, 13], [9, 11, 13]] := rfl
  have hr0_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 false = [[9, 10], [9, 13], [10, 12], [12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 12], [12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 11 true = [[9, 10], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 false = [[13], [9, 10], [10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [9, 10], [10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 12 true = [[9, 10], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 false = [[12], [9, 10], [9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [9, 10], [9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [12, 13], [9, 11, 13], [10, 11, 12]] 13 true = [[9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_422) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_376) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_878) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_378) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_378)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_877) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_877)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_879) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_879) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_875) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_875)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_419) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_877) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_877)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_881 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_560

theorem s_W5_rim_p_882 : FcLB (evalCNF [[9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_880 s_W5_rim_p_881

theorem s_W5_rim_p_883 : FcLB (evalCNF [[9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_882

theorem s_W5_rim_p_884 : FcLB (evalCNF [[1, 6], [9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_883

theorem s_W5_rim_p_885 : FcLB (evalCNF [[1, 6], [12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_863

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_886 : FcLB (evalCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 1 false = [[6], [5, 12, 13], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [5, 12, 13], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 1 true = [[5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 5 false = [[1, 6], [12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 5 true = [[1, 6], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 6 false = [[1], [5, 12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [5, 12, 13], [8, 9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 6 true = [[5, 12, 13], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 12, 13], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 8 false = [[1, 6], [9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hr1_8 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 8 true = [[1, 6], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 9 false = [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [8, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 9 true = [[1, 6], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 10 false = [[1, 6], [8, 9], [11, 12], [5, 12, 13], [6, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 6], [8, 9], [11, 12], [5, 12, 13], [6, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 10 true = [[1, 6], [5, 12, 13], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 11 false = [[1, 6], [10, 12], [5, 12, 13], [6, 9, 13], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [10, 12], [5, 12, 13], [6, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 11 true = [[1, 6], [5, 12, 13], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 12, 13], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 12 false = [[1, 6], [5, 13], [10, 11], [8, 9, 10], [6, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 6], [5, 13], [10, 11], [8, 9, 10], [6, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 12 true = [[1, 6], [8, 9, 10], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [8, 9, 10], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 13 false = [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] 13 true = [[1, 6], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [8, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 5, 6, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_869) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_864) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_864)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_864)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_864)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_864) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_864)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km4 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_864)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km4 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_864)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_869) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_869)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_869) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_869)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_885) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_853)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_853) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_816) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_816)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_851)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_851)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_851) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_817)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_873) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_817) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_827)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_887 : FcLB (evalCNF [[1, 6], [2, 8], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_886

theorem s_W5_rim_p_888 : FcLB (evalCNF [[9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_880 s_W5_rim_p_881

theorem s_W5_rim_p_889 : FcLB (evalCNF [[9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_888

theorem s_W5_rim_p_890 : FcLB (evalCNF [[8, 9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_889

theorem s_W5_rim_p_891 : FcLB (evalCNF [[2, 8], [8, 9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_890

theorem s_W5_rim_p_892 : FcLB (evalCNF [[2, 8], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_891

theorem s_W5_rim_p_893 : FcLB (evalCNF [[6, 9], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_894 : FcLB (evalCNF [[2, 8], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_895 : FcLB (evalCNF [[6, 9], [10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_498

theorem s_W5_rim_p_896 : FcLB (evalCNF [[8], [6, 9], [10, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_895

theorem s_W5_rim_p_897 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_W5_rim_p_898 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_897

theorem s_W5_rim_p_899 : FcLB (evalCNF [[10], [2, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_898

theorem s_W5_rim_p_900 : FcLB (evalCNF [[2, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_899

theorem s_W5_rim_p_901 : FcLB (evalCNF [[9], [2, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_900

theorem s_W5_rim_p_902 : FcLB (evalCNF [[8], [9], [10, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_754

theorem s_W5_rim_p_903 : FcLB (evalCNF [[2, 8], [6, 9], [10, 12], [8, 9, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_893 s_W5_rim_p_894 s_W5_rim_p_896 s_W5_rim_p_901 s_W5_rim_p_902

theorem s_W5_rim_p_904 : FcLB (evalCNF [[1, 6], [2, 8], [6, 9], [10, 12], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_903

theorem s_W5_rim_p_905 : FcLB (evalCNF [[2], [1, 6], [9, 10], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_825

theorem s_W5_rim_p_906 : FcLB (evalCNF [[8, 9], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_907 : FcLB (evalCNF [[1, 6], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_908 : FcLB (evalCNF [[8, 9], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_697

theorem s_W5_rim_p_909 : FcLB (evalCNF [[6], [8, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_908

theorem s_W5_rim_p_910 : FcLB (evalCNF [[11], [1, 6]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_911 : FcLB (evalCNF [[1, 6], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_910

theorem s_W5_rim_p_912 : FcLB (evalCNF [[9], [1, 6], [11, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_911

theorem s_W5_rim_p_913 : FcLB (evalCNF [[6], [9], [11, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_691

theorem s_W5_rim_p_914 : FcLB (evalCNF [[1, 6], [8, 9], [11, 12], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_906 s_W5_rim_p_907 s_W5_rim_p_909 s_W5_rim_p_912 s_W5_rim_p_913

theorem s_W5_rim_p_915 : FcLB (evalCNF [[1, 6], [2, 8], [8, 9], [11, 12], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_914

theorem s_W5_rim_p_916 : FcLB (evalCNF [[2, 8], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_917 : FcLB (evalCNF [[6], [2, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_916

theorem s_W5_rim_p_918 : FcLB (evalCNF [[2, 8], [6, 11], [8, 10], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_919 : FcLB (evalCNF [[1, 6], [2, 8], [6, 11], [8, 10], [10, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_917 s_W5_rim_p_918

theorem s_W5_rim_p_920 : FcLB (evalCNF [[1, 6], [2, 8], [6, 11], [8, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_919

theorem s_W5_rim_p_921 : FcLB (evalCNF [[6, 9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_701

theorem s_W5_rim_p_922 : FcLB (evalCNF [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_921

theorem s_W5_rim_p_923 : FcLB (evalCNF [[6, 9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_733

theorem s_W5_rim_p_924 : FcLB (evalCNF [[2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_923

theorem s_W5_rim_p_925 : FcLB (evalCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_926 : FcLB (evalCNF [[2, 8], [9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_685

theorem s_W5_rim_p_927 : FcLB (evalCNF [[1], [2, 8], [9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_926

theorem s_W5_rim_p_928 : FcLB (evalCNF [[1, 6], [2, 8], [10, 11], [6, 9, 11], [8, 9, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_731

theorem s_W5_rim_p_929 : FcLB (evalCNF [[2, 8], [10, 11], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_930 : FcLB (evalCNF [[2, 8], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_929

theorem s_W5_rim_p_931 : FcLB (evalCNF [[6], [2, 8], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_930

theorem s_W5_rim_p_932 : FcLB (evalCNF [[1, 6], [10, 11], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_933 : FcLB (evalCNF [[1, 6], [6, 9, 11], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_932

theorem s_W5_rim_p_934 : FcLB (evalCNF [[8], [1, 6], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_933

theorem s_W5_rim_p_935 : FcLB (evalCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 false = [[6], [2, 8], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 8], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 1 true = [[2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 2 false = [[8], [1, 6], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 6], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 2 true = [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 false = [[1], [2, 8], [9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 8], [9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 6 true = [[2, 8], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[2, 8], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 false = [[2], [1, 6], [9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[2], [1, 6], [9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 8 true = [[1, 6], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[1, 6], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 false = [[1, 6], [2, 8], [6, 11], [8, 10], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [2, 8], [6, 11], [8, 10], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 9 true = [[1, 6], [2, 8], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 8], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 false = [[1, 6], [2, 8], [8, 9], [11, 12], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 6], [2, 8], [8, 9], [11, 12], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 10 true = [[1, 6], [2, 8], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 8], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 false = [[1, 6], [2, 8], [6, 9], [10, 12], [8, 9, 10]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 11 true = [[1, 6], [2, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 8], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 false = [[1, 6], [2, 8], [10, 11], [6, 9, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[1, 6], [2, 8], [10, 11], [6, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10], [10, 11, 12]] 12 true = [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 8], [6, 9, 11], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 8, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_922) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_924) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_924) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_924)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_931) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_924) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_924)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_922) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_922) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_922) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_922) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_922)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_934) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_922) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_922)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_905)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_927) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_928) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_925)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_905) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_928) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_925)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_920)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_920) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_928) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_925)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_915) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_W5_rim_p_928) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_915)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_904) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_W5_rim_p_928) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_904)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_936 : FcLB (evalCNF [[1, 6], [2, 8], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_935

theorem s_W5_rim_p_937 : FcLB (evalCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_936

theorem s_W5_rim_p_938 : FcLB (evalCNF [[9, 10], [10, 11, 12], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_394

theorem s_W5_rim_p_939 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 6 false = [[14], [9, 10], [10, 11], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [9, 10], [10, 11], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 6 true = [[9, 10], [10, 11], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 9 false = [[10], [6, 14], [13, 14], [6, 11, 13]] := rfl
  have hr1_9 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 9 true = [[6, 14], [10, 11], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 11], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 10 false = [[9], [11], [6, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [6, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 10 true = [[6, 14], [13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 11 false = [[10], [6, 14], [13, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 14], [13, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 11 true = [[6, 14], [9, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [9, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 13 false = [[14], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 13 true = [[6, 14], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [9, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 14 false = [[6], [13], [9, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [9, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] 14 true = [[9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km3 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_435) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km3 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_616) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_617)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_617) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_619)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_619) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km4 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_618) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km4 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_583)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_940 : FcLB (evalCNF [[6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_661

theorem s_W5_rim_p_941 : FcLB (evalCNF [[6, 14], [12, 13, 14], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_488

theorem s_W5_rim_p_942 : FcLB (evalCNF [[6, 14], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_943 : FcLB (evalCNF [[6, 14], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_942

theorem s_W5_rim_p_944 : FcLB (evalCNF [[10], [6, 14], [6, 11, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_66

theorem s_W5_rim_p_945 : FcLB (evalCNF [[14], [9, 10], [9, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_394

theorem s_W5_rim_p_946 : FcLB (evalCNF [[9, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_947 : FcLB (evalCNF [[9, 10], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_946

theorem s_W5_rim_p_948 : FcLB (evalCNF [[9, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_949 : FcLB (evalCNF [[6], [9, 10], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_948

theorem s_W5_rim_p_950 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 10 :=
  have hn : isNormCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 6 false = [[14], [9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[14], [9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 6 true = [[9, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 9 false = [[10], [6, 14], [6, 11, 13], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 14], [6, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 9 true = [[6, 14], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 10 false = [[9], [6, 14], [11, 12], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [6, 14], [11, 12], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 10 true = [[6, 14], [12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 11 false = [[6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 11 true = [[6, 14], [9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 12 false = [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 12 true = [[6, 14], [9, 10], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 14], [9, 10], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 13 false = [[6, 14], [9, 10], [12, 14], [6, 9, 11], [10, 11, 12]] := rfl
  have hr1_13 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 13 true = [[6, 14], [9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [9, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 14 false = [[6], [9, 10], [12, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[6], [9, 10], [12, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 14 true = [[9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km6 hn hn1_6 hr1_6 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_943 rfl (le_of_ble rfl) s_W5_rim_p_944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_947 rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km5 hn hn0_14 hr1_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_947 rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_943 rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_941)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km5 hn hn0_14 hr1_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_943 rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_941) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_941)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_941) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_941)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_941)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_949 rfl (le_of_ble rfl) s_W5_rim_p_938) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_941) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_939) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_938)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_951 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_950

theorem s_W5_rim_p_952 : FcLB (evalCNF [[6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_951

theorem s_W5_rim_p_953 : FcLB (evalCNF [[1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_952

theorem s_W5_rim_p_954 : FcLB (evalCNF [[9, 10], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_951

theorem s_W5_rim_p_955 : FcLB (evalCNF [[2], [9, 10], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_954

theorem s_W5_rim_p_956 : FcLB (evalCNF [[2, 8], [6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_952

theorem s_W5_rim_p_957 : FcLB (evalCNF [[6, 14], [6, 11, 13], [10, 11, 12], [5, 12, 13, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_483

theorem s_W5_rim_p_958 : FcLB (evalCNF [[6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_957

theorem s_W5_rim_p_959 : FcLB (evalCNF [[1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_958

theorem s_W5_rim_p_960 : FcLB (evalCNF [[8], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_959

theorem s_W5_rim_p_961 : FcLB (evalCNF [[6, 14], [12, 13, 14], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_66

theorem s_W5_rim_p_962 : FcLB (evalCNF [[9, 10], [10, 11, 12], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_733

theorem s_W5_rim_p_963 : FcLB (evalCNF [[9, 10], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_964 : FcLB (evalCNF [[9, 10], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_963

theorem s_W5_rim_p_965 : FcLB (evalCNF [[6, 14], [11, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_966 : FcLB (evalCNF [[6, 14], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_965

theorem s_W5_rim_p_967 : FcLB (evalCNF [[6, 14], [11, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_968 : FcLB (evalCNF [[9], [6, 14], [11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_967

theorem s_W5_rim_p_969 : FcLB (evalCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 10 :=
  have hn : isNormCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 6 false = [[14], [9, 10], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[14], [9, 10], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 6 true = [[9, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 9 false = [[10], [6, 14], [6, 11, 13], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10], [6, 14], [6, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 9 true = [[6, 14], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 14], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 10 false = [[9], [6, 14], [11, 12], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [6, 14], [11, 12], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 10 true = [[6, 14], [12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 11 false = [[6, 14], [9, 10], [10, 12], [6, 9, 13], [12, 13, 14]] := rfl
  have hr1_11 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 11 true = [[6, 14], [9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 12 false = [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 14], [9, 10], [10, 11], [13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 12 true = [[6, 14], [9, 10], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 14], [9, 10], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 13 false = [[6, 14], [9, 10], [12, 14], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 14], [9, 10], [12, 14], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 13 true = [[6, 14], [9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [9, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 14 false = [[6], [9, 10], [12, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[6], [9, 10], [12, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] 14 true = [[9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km5 hn hn1_9 hr1_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_964 rfl (le_of_ble rfl) s_W5_rim_p_945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_964 rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km5 hn hn0_14 hr1_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_964 rfl (le_of_ble rfl) s_W5_rim_p_945) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_966 rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km5 hn hn0_14 hr1_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_966 rfl (le_of_ble rfl) s_W5_rim_p_944) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km4 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_961) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_961)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_961) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_961)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_968 rfl (le_of_ble rfl) s_W5_rim_p_961) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_961) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_961)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_940) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_749)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_620) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_749) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_962)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_970 : FcLB (evalCNF [[9, 10], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_969

theorem s_W5_rim_p_971 : FcLB (evalCNF [[1, 6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_970

theorem s_W5_rim_p_972 : FcLB (evalCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_971

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_973 : FcLB (evalCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]]) 15 :=
  have hn : isNormCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 1 false = [[2, 8], [6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn0_1 : isNormCNF [[2, 8], [6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_1 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 1 true = [[2, 8], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 2 false = [[8], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_2 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 2 true = [[1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 5 false = [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 5 true = [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 6 false = [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [5, 12, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[1, 14], [2, 8], [8, 9, 10], [9, 11, 13], [10, 11, 12], [5, 12, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 6 true = [[2, 8], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[2, 8], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 8 false = [[2], [9, 10], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn0_8 : isNormCNF [[2], [9, 10], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 8 true = [[1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 6, 14], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 9 false = [[2, 8], [8, 10], [1, 6, 14], [6, 11, 13], [10, 11, 12], [5, 12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 8], [8, 10], [1, 6, 14], [6, 11, 13], [10, 11, 12], [5, 12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 9 true = [[2, 8], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[2, 8], [1, 6, 14], [10, 11, 12], [5, 12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 10 false = [[2, 8], [8, 9], [11, 12], [1, 6, 14], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hr1_10 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 10 true = [[2, 8], [1, 6, 14], [5, 12, 13, 14], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 8], [1, 6, 14], [5, 12, 13, 14], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 11 false = [[2, 8], [10, 12], [1, 6, 14], [6, 9, 13], [8, 9, 10], [5, 12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[2, 8], [10, 12], [1, 6, 14], [6, 9, 13], [8, 9, 10], [5, 12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 11 true = [[2, 8], [1, 6, 14], [8, 9, 10], [5, 12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 8], [1, 6, 14], [8, 9, 10], [5, 12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 12 false = [[2, 8], [10, 11], [1, 6, 14], [5, 13, 14], [8, 9, 10], [6, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 8], [10, 11], [1, 6, 14], [5, 13, 14], [8, 9, 10], [6, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 12 true = [[2, 8], [1, 6, 14], [8, 9, 10], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 8], [1, 6, 14], [8, 9, 10], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 13 false = [[2, 8], [1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[2, 8], [1, 6, 14], [5, 12, 14], [6, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 13 true = [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 14 false = [[1, 6], [2, 8], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 6], [2, 8], [5, 12, 13], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 8], [1, 6, 14], [8, 9, 10], [10, 11, 12], [5, 12, 13, 14], [6, 9, 11, 13]] 14 true = [[2, 8], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[2, 8], [8, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km4 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_W5_rim_p_956) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_892) (fg_km4 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_953) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_960) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_953)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_937)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_972) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_937) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_477) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_477)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_955) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_487) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_487)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_482) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_482)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_555) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_555)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_629) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_629)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_761) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_887)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_974 : FcLB (evalCNF [[2, 8], [1, 6, 14], [10, 11, 12], [3, 8, 9, 10], [5, 12, 13, 14], [6, 9, 11, 13]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_973

theorem s_W5_rim_p_975 : FcLB (evalCNF [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_570

theorem s_W5_rim_p_976 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_977 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_976

theorem s_W5_rim_p_978 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_559

theorem s_W5_rim_p_979 : FcLB (evalCNF [[2, 7], [9, 10], [10, 11], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_978

theorem s_W5_rim_p_980 : FcLB (evalCNF [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_979

theorem s_W5_rim_p_981 : FcLB (evalCNF [[2], [1, 6]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_982 : FcLB (evalCNF [[1, 6], [2, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_981

theorem s_W5_rim_p_983 : FcLB (evalCNF [[10], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_982

theorem s_W5_rim_p_984 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_983

theorem s_W5_rim_p_985 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_986 : FcLB (evalCNF [[10], [1, 6], [2, 7], [6, 7, 9]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_985

theorem s_W5_rim_p_987 : FcLB (evalCNF [[9, 10], [10, 11], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_582

theorem s_W5_rim_p_988 : FcLB (evalCNF [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_987

theorem s_W5_rim_p_989 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_433

theorem s_W5_rim_p_990 : FcLB (evalCNF [[9, 10], [10, 11], [6, 7, 9, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_989

theorem s_W5_rim_p_991 : FcLB (evalCNF [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_990

theorem s_W5_rim_p_992 : FcLB (evalCNF [[1, 6], [2, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_322

theorem s_W5_rim_p_993 : FcLB (evalCNF [[9], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_992

theorem s_W5_rim_p_994 : FcLB (evalCNF [[9], [11], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_993

theorem s_W5_rim_p_995 : FcLB (evalCNF [[10], [1, 6], [2, 7], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_976

theorem s_W5_rim_p_996 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 false = [[6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 1 true = [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 false = [[7], [1, 6], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 2 true = [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 false = [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 6 true = [[2, 7], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [9, 10], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 false = [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [9, 10], [10, 11], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 7 true = [[1, 6], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 false = [[10], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 6], [2, 7], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 9 true = [[1, 6], [2, 7], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 false = [[9], [11], [1, 6], [2, 7]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [2, 7]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 10 true = [[1, 6], [2, 7], [6, 7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [6, 7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 false = [[10], [1, 6], [2, 7], [6, 7, 9]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] 11 true = [[1, 6], [2, 7], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [9, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_988) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_988)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_991) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_991)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_980) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_980)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_975)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_975) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_975)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977) (fg_km6 hn hn1_9 hr1_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_994 rfl (le_of_ble rfl) s_W5_rim_p_977) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_977)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_995) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_984 rfl (le_of_ble rfl) s_W5_rim_p_986)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km6 hn hn0_10 hr0_10 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_984 rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_986) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_977)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_997 : FcLB (evalCNF [[5], [1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_996

theorem s_W5_rim_p_998 : FcLB (evalCNF [[2, 7], [5, 13], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_999 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
