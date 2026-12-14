import FcKernel.CertHelpers
import FcKernel.Certs.W5_spk_p_c0
import FcKernel.Certs.W5_spk_p_c1
import FcKernel.Certs.W5_spk_p_c2
import FcKernel.Certs.W5_spk_p_c3

namespace FcKernel.Certs

theorem s_W5_spk_p_1000 : FcLB (evalCNF [[6, 7], [3, 9, 10], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_999

theorem s_W5_spk_p_1001 : FcLB (evalCNF [[12], [6, 7], [3, 9, 10], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1000

theorem s_W5_spk_p_1002 : FcLB (evalCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 3 false = [[6, 7], [9, 10], [12, 14], [7, 9, 11], [10, 11, 12]] := rfl
  have hn0_3 : isNormCNF [[6, 7], [9, 10], [12, 14], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_3 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 3 true = [[6, 7], [12, 14], [7, 9, 11], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [12, 14], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 6 false = [[7], [12, 14], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[7], [12, 14], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 6 true = [[12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 7 false = [[6], [9, 11], [12, 14], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 11], [12, 14], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 7 true = [[12, 14], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[12, 14], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 9 false = [[3, 10], [6, 7], [7, 11], [12, 14], [10, 11, 12]] := rfl
  have hr1_9 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 9 true = [[6, 7], [12, 14], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [12, 14], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 10 false = [[3, 9], [6, 7], [11, 12], [12, 14], [7, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[3, 9], [6, 7], [11, 12], [12, 14], [7, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 10 true = [[6, 7], [12, 14], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [12, 14], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 11 false = [[6, 7], [7, 9], [10, 12], [12, 14], [3, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[6, 7], [7, 9], [10, 12], [12, 14], [3, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 11 true = [[6, 7], [12, 14], [3, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [12, 14], [3, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 12 false = [[14], [6, 7], [10, 11], [3, 9, 10], [7, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[14], [6, 7], [10, 11], [3, 9, 10], [7, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 12 true = [[6, 7], [3, 9, 10], [7, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [3, 9, 10], [7, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 14 false = [[12], [6, 7], [3, 9, 10], [7, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[12], [6, 7], [3, 9, 10], [7, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] 14 true = [[6, 7], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_988) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_995) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_989)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_995) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_995) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_995) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_989)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_995) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_989)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn0_3 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn1_3 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_988) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_988)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_998) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_988) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_988)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_960)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_992) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_960) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_975) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_975)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_980) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_980)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1001) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_984) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_963) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_984)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1003 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_845

theorem s_W5_spk_p_1004 : FcLB (evalCNF [[6], [3, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1003

theorem s_W5_spk_p_1005 : FcLB (evalCNF [[3, 9], [6, 7], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_865

theorem s_W5_spk_p_1006 : FcLB (evalCNF [[6, 7], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_555

theorem s_W5_spk_p_1007 : FcLB (evalCNF [[3], [6, 7], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1006

theorem s_W5_spk_p_1008 : FcLB (evalCNF [[3, 9], [6, 7], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_863

theorem s_W5_spk_p_1009 : FcLB (evalCNF [[6, 7], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_890

theorem s_W5_spk_p_1010 : FcLB (evalCNF [[13], [3, 9], [6, 7]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_873

theorem s_W5_spk_p_1011 : FcLB (evalCNF [[11], [13], [3, 9], [6, 7]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1010

theorem s_W5_spk_p_1012 : FcLB (evalCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 3 false = [[9], [6, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [6, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 3 true = [[6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 6 false = [[7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 6 true = [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[6], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[3], [6, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [6, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[6, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [3, 9], [6, 7], [7, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[3, 9], [6, 7], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 9], [6, 7], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [3, 9], [6, 7]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [3, 9], [6, 7]] = true := rfl
  have hr1_12 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[3, 9], [6, 7], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[3, 9], [6, 7], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [3, 9], [6, 7], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [3, 9], [6, 7], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[3, 9], [6, 7], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[3, 9], [6, 7], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[3, 9], [6, 7], [11, 12]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_888)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_spk_p_1009)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1009)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_888)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_888)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_888)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_888) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_888)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1004)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1007)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1008 rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_876) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1008 rfl (le_of_ble rfl) s_W5_spk_p_876)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_866) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1011 rfl (le_of_ble rfl) s_W5_spk_p_1005) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1005)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1013 : FcLB (evalCNF [[3, 9], [6, 7], [11, 12], [12, 13, 14], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1012

theorem s_W5_spk_p_1014 : FcLB (evalCNF [[12, 13], [3, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_316 s_W5_spk_p_268

theorem s_W5_spk_p_1015 : FcLB (evalCNF [[3, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1014

theorem s_W5_spk_p_1016 : FcLB (evalCNF [[6], [3, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1015

theorem s_W5_spk_p_1017 : FcLB (evalCNF [[12, 13], [3, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_844 s_W5_spk_p_846

theorem s_W5_spk_p_1018 : FcLB (evalCNF [[12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1017

theorem s_W5_spk_p_1019 : FcLB (evalCNF [[3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1018

theorem s_W5_spk_p_1020 : FcLB (evalCNF [[10, 11, 12], [12, 13, 14], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_269

theorem s_W5_spk_p_1021 : FcLB (evalCNF [[6, 7], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1020

theorem s_W5_spk_p_1022 : FcLB (evalCNF [[3, 9, 10], [9, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_292

theorem s_W5_spk_p_1023 : FcLB (evalCNF [[3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1022

theorem s_W5_spk_p_1024 : FcLB (evalCNF [[6, 7], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1023

theorem s_W5_spk_p_1025 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13], [3, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1026 : FcLB (evalCNF [[9, 13], [10, 12], [3, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1027 : FcLB (evalCNF [[9, 13], [10, 12], [3, 9, 10], [12, 13, 14]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1025 s_W5_spk_p_1026

theorem s_W5_spk_p_1028 : FcLB (evalCNF [[10, 12], [3, 9, 10], [7, 9, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1027

theorem s_W5_spk_p_1029 : FcLB (evalCNF [[6, 7], [10, 12], [3, 9, 10], [7, 9, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1028

theorem s_W5_spk_p_1030 : FcLB (evalCNF [[9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_101

theorem s_W5_spk_p_1031 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1030

theorem s_W5_spk_p_1032 : FcLB (evalCNF [[6, 7], [12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1018

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_1033 : FcLB (evalCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 3 false = [[6, 7], [9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] := rfl
  have hr1_3 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 3 true = [[6, 7], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 6 false = [[7], [3, 9, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [3, 9, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 6 true = [[3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 7 false = [[6], [3, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [3, 9, 10], [9, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 7 true = [[3, 9, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[3, 9, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 9 false = [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[3, 10], [6, 7], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 9 true = [[6, 7], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 10 false = [[3, 9], [6, 7], [11, 12], [12, 13, 14], [7, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3, 9], [6, 7], [11, 12], [12, 13, 14], [7, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 10 true = [[6, 7], [12, 13, 14], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [12, 13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 11 false = [[6, 7], [10, 12], [3, 9, 10], [7, 9, 13], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 7], [10, 12], [3, 9, 10], [7, 9, 13], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 11 true = [[6, 7], [3, 9, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [3, 9, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 12 false = [[6, 7], [10, 11], [13, 14], [3, 9, 10], [7, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [10, 11], [13, 14], [3, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 12 true = [[6, 7], [3, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [3, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 13 false = [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 7], [12, 14], [3, 9, 10], [7, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 13 true = [[6, 7], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 14 false = [[6, 7], [12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[6, 7], [12, 13], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [7, 9, 11, 13]] 14 true = [[6, 7], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [3, 9, 10], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [3, 6, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1031) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1021)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km4 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1019)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_925)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1016) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_925) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1013) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1029) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1024)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_947) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_947)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002) (fg_km2_d1 hn hr0_14 rfl (le_of_ble rfl) s_W5_spk_p_1032) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1002)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1034 : FcLB (evalCNF [[6, 7], [3, 9, 10], [10, 11, 12], [12, 13, 14], [0, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1033

theorem s_W5_spk_p_1035 : FcLB (evalCNF [[6, 7], [3, 9, 10], [12, 13, 14], [4, 10, 11, 12], [0, 7, 9, 11, 13]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1034

theorem s_W5_spk_p_1036 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_939

theorem s_W5_spk_p_1037 : FcLB (evalCNF [[14], [6, 7], [9, 10], [10, 11], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1036

theorem s_W5_spk_p_1038 : FcLB (evalCNF [[6, 7], [13, 14], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1039 : FcLB (evalCNF [[6, 7], [13, 14], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1038

theorem s_W5_spk_p_1040 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_744

theorem s_W5_spk_p_1041 : FcLB (evalCNF [[6], [9, 10], [10, 11], [13, 14], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1040

theorem s_W5_spk_p_1042 : FcLB (evalCNF [[14], [6, 7]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_613

theorem s_W5_spk_p_1043 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1042

theorem s_W5_spk_p_1044 : FcLB (evalCNF [[10], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1043

theorem s_W5_spk_p_1045 : FcLB (evalCNF [[6, 7], [10, 11], [13, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1044

theorem s_W5_spk_p_1046 : FcLB (evalCNF [[10], [6, 7], [13, 14], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_609

theorem s_W5_spk_p_1047 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_930

theorem s_W5_spk_p_1048 : FcLB (evalCNF [[9, 10], [10, 11], [13, 14], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1047

theorem s_W5_spk_p_1049 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_99

theorem s_W5_spk_p_1050 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1049

theorem s_W5_spk_p_1051 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_447

theorem s_W5_spk_p_1052 : FcLB (evalCNF [[11], [6, 7], [13, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1051

theorem s_W5_spk_p_1053 : FcLB (evalCNF [[9], [11], [6, 7], [13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1052

theorem s_W5_spk_p_1054 : FcLB (evalCNF [[10], [6, 7], [13, 14], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1038

theorem s_W5_spk_p_1055 : FcLB (evalCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 6 false = [[7], [9, 10], [10, 11], [13, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [9, 10], [10, 11], [13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 6 true = [[9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 7 false = [[6], [9, 10], [10, 11], [13, 14], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6], [9, 10], [10, 11], [13, 14], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 7 true = [[9, 10], [10, 11], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 9 false = [[10], [6, 7], [13, 14], [7, 11, 13]] := rfl
  have hr1_9 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 9 true = [[6, 7], [10, 11], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [10, 11], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 10 false = [[9], [11], [6, 7], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [6, 7], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 10 true = [[6, 7], [13, 14], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 11 false = [[10], [6, 7], [13, 14], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 7], [13, 14], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 11 true = [[6, 7], [9, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [9, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 13 false = [[14], [6, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [6, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 13 true = [[6, 7], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [9, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 14 false = [[13], [6, 7], [9, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[13], [6, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [9, 10], [10, 11], [13, 14], [7, 9, 11, 13]] 14 true = [[6, 7], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_1048)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km3 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1054) (fg_km3 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1048) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1054) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km3 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1041) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1045 rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1054) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1045 rfl (le_of_ble rfl) s_W5_spk_p_1046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1046) (fg_km4 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1054) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1053 rfl (le_of_ble rfl) s_W5_spk_p_1039) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1039)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1054) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1054) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km4 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1050)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1037) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_1050)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1056 : FcLB (evalCNF [[6, 7], [9, 10], [13, 14], [4, 10, 11], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1055

theorem s_W5_spk_p_1057 : FcLB (evalCNF [[4, 11], [7, 8], [8, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_897

theorem s_W5_spk_p_1058 : FcLB (evalCNF [[14], [4, 11], [7, 8], [8, 9], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1057

theorem s_W5_spk_p_1059 : FcLB (evalCNF [[4, 11], [13, 14], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1060 : FcLB (evalCNF [[4, 11], [13, 14], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1059

theorem s_W5_spk_p_1061 : FcLB (evalCNF [[7, 8], [8, 9], [13, 14], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_418

theorem s_W5_spk_p_1062 : FcLB (evalCNF [[4], [7, 8], [8, 9], [13, 14], [7, 9, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1061

theorem s_W5_spk_p_1063 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_464

theorem s_W5_spk_p_1064 : FcLB (evalCNF [[14], [4, 11]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1063

theorem s_W5_spk_p_1065 : FcLB (evalCNF [[4, 11], [13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1064

theorem s_W5_spk_p_1066 : FcLB (evalCNF [[8], [4, 11], [13, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1065

theorem s_W5_spk_p_1067 : FcLB (evalCNF [[4, 11], [7, 8], [13, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1066

theorem s_W5_spk_p_1068 : FcLB (evalCNF [[4, 11], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1069 : FcLB (evalCNF [[8], [4, 11], [13, 14], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1068

theorem s_W5_spk_p_1070 : FcLB (evalCNF [[7, 8], [8, 9], [13, 14], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_903

theorem s_W5_spk_p_1071 : FcLB (evalCNF [[7, 8], [8, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_475

theorem s_W5_spk_p_1072 : FcLB (evalCNF [[4, 11], [7, 8], [8, 9], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1071

theorem s_W5_spk_p_1073 : FcLB (evalCNF [[13], [4, 11]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_717

theorem s_W5_spk_p_1074 : FcLB (evalCNF [[4, 11], [13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1073

theorem s_W5_spk_p_1075 : FcLB (evalCNF [[7], [4, 11], [13, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1074

theorem s_W5_spk_p_1076 : FcLB (evalCNF [[7], [9], [4, 11], [13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1075

theorem s_W5_spk_p_1077 : FcLB (evalCNF [[8], [4, 11], [13, 14], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1059

theorem s_W5_spk_p_1078 : FcLB (evalCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_4 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 4 false = [[11], [7, 8], [8, 9], [13, 14]] := rfl
  have hn0_4 : isNormCNF [[11], [7, 8], [8, 9], [13, 14]] = true := rfl
  have hr1_4 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 4 true = [[7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] := rfl
  have hn1_4 : isNormCNF [[7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 7 false = [[8], [4, 11], [13, 14], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [4, 11], [13, 14], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 7 true = [[4, 11], [8, 9], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[4, 11], [8, 9], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 8 false = [[7], [9], [4, 11], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [9], [4, 11], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 8 true = [[4, 11], [13, 14], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[4, 11], [13, 14], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 9 false = [[8], [4, 11], [13, 14], [7, 11, 13]] := rfl
  have hr1_9 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 9 true = [[4, 11], [7, 8], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [7, 8], [13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 11 false = [[4], [7, 8], [8, 9], [13, 14], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[4], [7, 8], [8, 9], [13, 14], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 11 true = [[7, 8], [8, 9], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 13 false = [[14], [4, 11], [7, 8], [8, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [4, 11], [7, 8], [8, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 13 true = [[4, 11], [7, 8], [8, 9]] := rfl
  have hn1_13 : isNormCNF [[4, 11], [7, 8], [8, 9]] = true := rfl
  have hr0_14 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 14 false = [[13], [4, 11], [7, 8], [8, 9]] := rfl
  have hn0_14 : isNormCNF [[13], [4, 11], [7, 8], [8, 9]] = true := rfl
  have hr1_14 : restrictCNF [[4, 11], [7, 8], [8, 9], [13, 14], [7, 9, 11, 13]] 14 true = [[4, 11], [7, 8], [8, 9], [7, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[4, 11], [7, 8], [8, 9], [7, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [4, 7, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1077) (fg_km3 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km3 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_W5_spk_p_1070)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km4 hn hn0_4 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_4 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km2_d2 hn hn0_4 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1070) (fg_km2_d2 hn hn1_4 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1077) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060) (fg_km6 hn hn1_7 hr1_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1076 rfl (le_of_ble rfl) s_W5_spk_p_1060) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km6 hn hn1_7 hr1_7 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1067 rfl (le_of_ble rfl) s_W5_spk_p_1069)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1077) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1077) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km4 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km6 hn hn0_8 hr0_8 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1067 rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1060)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1069) (fg_km4 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1062) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1072)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1058) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_1072)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1079 : FcLB (evalCNF [[4, 11], [8, 9], [13, 14], [6, 7, 8], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1078

theorem s_W5_spk_p_1080 : FcLB (evalCNF [[8], [10, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_570

theorem s_W5_spk_p_1081 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1080

theorem s_W5_spk_p_1082 : FcLB (evalCNF [[10, 11], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_86

theorem s_W5_spk_p_1083 : FcLB (evalCNF [[9, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1084 : FcLB (evalCNF [[10, 11], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1083

theorem s_W5_spk_p_1085 : FcLB (evalCNF [[7, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1086 : FcLB (evalCNF [[7, 8], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1085

theorem s_W5_spk_p_1087 : FcLB (evalCNF [[7], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_308

theorem s_W5_spk_p_1088 : FcLB (evalCNF [[8], [9, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1083

theorem s_W5_spk_p_1089 : FcLB (evalCNF [[7, 8], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1090 : FcLB (evalCNF [[10], [7, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1089

theorem s_W5_spk_p_1091 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1092 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1088) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1091) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1091) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1081) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1081)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1086) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1086)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1086) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1086)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1093 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_393

theorem s_W5_spk_p_1094 : FcLB (evalCNF [[7, 8], [4, 10, 11], [7, 9, 11], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1092 s_W5_spk_p_1093

theorem s_W5_spk_p_1095 : FcLB (evalCNF [[4, 10, 11], [6, 7, 8], [7, 9, 11], [8, 9, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1094

theorem s_W5_spk_p_1096 : FcLB (evalCNF [[14], [4, 10, 11], [6, 7, 8], [7, 9, 11], [8, 9, 10]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1095

theorem s_W5_spk_p_1097 : FcLB (evalCNF [[7], [10, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_285

theorem s_W5_spk_p_1098 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1097

theorem s_W5_spk_p_1099 : FcLB (evalCNF [[7, 8], [7, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1100 : FcLB (evalCNF [[7, 8], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1099

theorem s_W5_spk_p_1101 : FcLB (evalCNF [[9, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1102 : FcLB (evalCNF [[8], [9, 11], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1101

theorem s_W5_spk_p_1103 : FcLB (evalCNF [[7], [9, 10], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_86

theorem s_W5_spk_p_1104 : FcLB (evalCNF [[7, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1105 : FcLB (evalCNF [[11], [7, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1104

theorem s_W5_spk_p_1106 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1107 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1082)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1103) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1084)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1100) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1106) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1106) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1098) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1098)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1100) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1100)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1108 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_897

theorem s_W5_spk_p_1109 : FcLB (evalCNF [[7, 8], [4, 10, 11], [7, 9, 11], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1107 s_W5_spk_p_1108

theorem s_W5_spk_p_1110 : FcLB (evalCNF [[7, 8], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1109

theorem s_W5_spk_p_1111 : FcLB (evalCNF [[4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1110

theorem s_W5_spk_p_1112 : FcLB (evalCNF [[6, 7, 8], [7, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1093

theorem s_W5_spk_p_1113 : FcLB (evalCNF [[6, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1112

theorem s_W5_spk_p_1114 : FcLB (evalCNF [[13, 14], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1113

theorem s_W5_spk_p_1115 : FcLB (evalCNF [[10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_799

theorem s_W5_spk_p_1116 : FcLB (evalCNF [[4, 10, 11], [7, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1115

theorem s_W5_spk_p_1117 : FcLB (evalCNF [[4, 10, 11], [8, 9, 10], [7, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1116

theorem s_W5_spk_p_1118 : FcLB (evalCNF [[13, 14], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1117

theorem s_W5_spk_p_1119 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [4, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1120 : FcLB (evalCNF [[7, 11], [8, 10], [4, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1121 : FcLB (evalCNF [[7, 11], [8, 10], [4, 10, 11], [6, 7, 8]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1119 s_W5_spk_p_1120

theorem s_W5_spk_p_1122 : FcLB (evalCNF [[8, 10], [4, 10, 11], [6, 7, 8], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1121

theorem s_W5_spk_p_1123 : FcLB (evalCNF [[8, 10], [13, 14], [4, 10, 11], [6, 7, 8], [7, 11, 13]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1122

theorem s_W5_spk_p_1124 : FcLB (evalCNF [[11], [7, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_388

theorem s_W5_spk_p_1125 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1124

theorem s_W5_spk_p_1126 : FcLB (evalCNF [[7, 8], [7, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1127 : FcLB (evalCNF [[7, 8], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1126

theorem s_W5_spk_p_1128 : FcLB (evalCNF [[7, 8], [8, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1129 : FcLB (evalCNF [[7, 8], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1128

theorem s_W5_spk_p_1130 : FcLB (evalCNF [[7, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1131 : FcLB (evalCNF [[10, 11], [7, 9, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1130

theorem s_W5_spk_p_1132 : FcLB (evalCNF [[11], [7, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1128

theorem s_W5_spk_p_1133 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1134 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [7, 9]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1131) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1131)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1133) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1125) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1133) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1125)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1087) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1131) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1131)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1090) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1132) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1135 : FcLB (evalCNF [[10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_939

theorem s_W5_spk_p_1136 : FcLB (evalCNF [[10, 11], [6, 7, 8], [7, 9, 11], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1134 s_W5_spk_p_1135

theorem s_W5_spk_p_1137 : FcLB (evalCNF [[10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1136

theorem s_W5_spk_p_1138 : FcLB (evalCNF [[10, 11], [13, 14], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1137

theorem s_W5_spk_p_1139 : FcLB (evalCNF [[7, 8], [13, 14], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1110

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_1140 : FcLB (evalCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_4 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 4 false = [[10, 11], [13, 14], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hr1_4 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 4 true = [[13, 14], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_4 : isNormCNF [[13, 14], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 6 false = [[7, 8], [13, 14], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[7, 8], [13, 14], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 6 true = [[13, 14], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[13, 14], [4, 10, 11], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 7 false = [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [13, 14], [4, 10, 11], [8, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 7 true = [[13, 14], [4, 10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[13, 14], [4, 10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 8 false = [[6, 7], [9, 10], [13, 14], [4, 10, 11], [7, 9, 11, 13]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [9, 10], [13, 14], [4, 10, 11], [7, 9, 11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 8 true = [[13, 14], [4, 10, 11], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[13, 14], [4, 10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 9 false = [[8, 10], [13, 14], [4, 10, 11], [6, 7, 8], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[8, 10], [13, 14], [4, 10, 11], [6, 7, 8], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 9 true = [[13, 14], [4, 10, 11], [6, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[13, 14], [4, 10, 11], [6, 7, 8]] = true := rfl
  have hr0_10 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 10 false = [[4, 11], [8, 9], [13, 14], [6, 7, 8], [7, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [8, 9], [13, 14], [6, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 10 true = [[13, 14], [6, 7, 8], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [6, 7, 8], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 11 false = [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[4, 10], [13, 14], [6, 7, 8], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 11 true = [[13, 14], [6, 7, 8], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[13, 14], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 13 false = [[14], [4, 10, 11], [6, 7, 8], [7, 9, 11], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[14], [4, 10, 11], [6, 7, 8], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 13 true = [[4, 10, 11], [6, 7, 8], [8, 9, 10]] := rfl
  have hn1_13 : isNormCNF [[4, 10, 11], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 14 false = [[13], [4, 10, 11], [6, 7, 8], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[13], [4, 10, 11], [6, 7, 8], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] 14 true = [[4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[4, 10, 11], [6, 7, 8], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [4, 6, 7, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1138) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1114)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_754)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1139) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1118)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_754)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_754)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km3 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_754) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1056) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1123) (fg_km4 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1079) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_517)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_517) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1111) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1096) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_1111)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1141 : FcLB (evalCNF [[13, 14], [4, 10, 11], [6, 7, 8], [8, 9, 10], [0, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1140

theorem s_W5_spk_p_1142 : FcLB (evalCNF [[13, 14], [4, 10, 11], [6, 7, 8], [3, 8, 9, 10], [0, 7, 9, 11, 13]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1141

theorem s_W5_spk_p_1143 : FcLB (evalCNF [[10, 11], [6, 7, 8], [8, 9, 10], [0, 7, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1136

theorem s_W5_spk_p_1144 : FcLB (evalCNF [[10, 11], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1143

theorem s_W5_spk_p_1145 : FcLB (evalCNF [[6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1144

theorem s_W5_spk_p_1146 : FcLB (evalCNF [[6, 7, 8], [10, 11, 12], [3, 8, 9, 10], [0, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1145

theorem s_W5_spk_p_1147 : FcLB (evalCNF [[6, 7, 8], [3, 8, 9, 10], [4, 10, 11, 12], [0, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1146

theorem s_W5_spk_p_1148 : FcLB (evalCNF [[14], [10, 11], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1144

theorem s_W5_spk_p_1149 : FcLB (evalCNF [[9, 11], [11, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1150 : FcLB (evalCNF [[8], [9, 11], [11, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1149

theorem s_W5_spk_p_1151 : FcLB (evalCNF [[6, 8], [8, 9], [9, 11], [11, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1150 s_W5_spk_p_109

theorem s_W5_spk_p_1152 : FcLB (evalCNF [[6, 8], [8, 9], [11, 12], [12, 14], [0, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1151

theorem s_W5_spk_p_1153 : FcLB (evalCNF [[6, 8], [12, 14], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1154 : FcLB (evalCNF [[9, 11], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_739

theorem s_W5_spk_p_1155 : FcLB (evalCNF [[6, 8], [9, 11], [8, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1154

theorem s_W5_spk_p_1156 : FcLB (evalCNF [[6, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1155

theorem s_W5_spk_p_1157 : FcLB (evalCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_0 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 0 false = [[6, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn0_0 : isNormCNF [[6, 8], [9, 11], [12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_0 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 0 true = [[6, 8], [12, 14], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_0 : isNormCNF [[6, 8], [12, 14], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 6 false = [[8], [12, 14], [0, 9, 11], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[8], [12, 14], [0, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 6 true = [[12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 8 false = [[6], [9, 10], [12, 14], [0, 9, 11], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [9, 10], [12, 14], [0, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 8 true = [[12, 14], [0, 9, 11], [10, 11, 12]] := rfl
  have hn1_8 : isNormCNF [[12, 14], [0, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 9 false = [[0, 11], [6, 8], [8, 10], [12, 14], [10, 11, 12]] := rfl
  have hr1_9 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 9 true = [[6, 8], [12, 14], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [12, 14], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 10 false = [[6, 8], [8, 9], [11, 12], [12, 14], [0, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[6, 8], [8, 9], [11, 12], [12, 14], [0, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 10 true = [[6, 8], [12, 14], [0, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [12, 14], [0, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 11 false = [[0, 9], [6, 8], [10, 12], [12, 14], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 9], [6, 8], [10, 12], [12, 14], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 11 true = [[6, 8], [12, 14], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [12, 14], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 12 false = [[14], [6, 8], [10, 11], [0, 9, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[14], [6, 8], [10, 11], [0, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 12 true = [[6, 8], [0, 9, 11], [8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [0, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 14 false = [[12], [6, 8], [0, 9, 11], [8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[12], [6, 8], [0, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [12, 14], [0, 9, 11], [8, 9, 10], [10, 11, 12]] 14 true = [[6, 8], [0, 9, 11], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [0, 9, 11], [8, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [0, 6, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1156) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_1156) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1156) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_1156) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km4 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1156) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_812) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_792) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_792)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_771) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_784) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_768) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_809) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_796) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_802) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_796)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1158 : FcLB (evalCNF [[6, 8], [12, 14], [0, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1157

theorem s_W5_spk_p_1159 : FcLB (evalCNF [[6, 7], [12, 14], [3, 9, 10], [10, 11, 12], [0, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1002

theorem s_W5_spk_p_1160 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1161 : FcLB (evalCNF [[12], [7, 8], [7, 11], [8, 10]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1160

theorem s_W5_spk_p_1162 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1161 s_W5_spk_p_672

theorem s_W5_spk_p_1163 : FcLB (evalCNF [[7, 11], [12, 14], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1164 : FcLB (evalCNF [[7, 11], [8, 10], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1165 : FcLB (evalCNF [[7, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_641

theorem s_W5_spk_p_1166 : FcLB (evalCNF [[10], [7, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1165

theorem s_W5_spk_p_1167 : FcLB (evalCNF [[11], [8, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_212

theorem s_W5_spk_p_1168 : FcLB (evalCNF [[7, 11], [8, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1167

theorem s_W5_spk_p_1169 : FcLB (evalCNF [[12], [7, 11], [8, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1168

theorem s_W5_spk_p_1170 : FcLB (evalCNF [[10], [12], [7, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_633

theorem s_W5_spk_p_1171 : FcLB (evalCNF [[7, 11], [8, 10], [12, 14], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_spk_p_1163 s_W5_spk_p_1164 s_W5_spk_p_1166 s_W5_spk_p_1169 s_W5_spk_p_1170

theorem s_W5_spk_p_1172 : FcLB (evalCNF [[7, 11], [8, 10], [12, 14], [6, 7, 8], [10, 11, 12]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1162 s_W5_spk_p_1171

theorem s_W5_spk_p_1173 : FcLB (evalCNF [[8, 10], [12, 14], [0, 7, 11], [6, 7, 8], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1172

theorem s_W5_spk_p_1174 : FcLB (evalCNF [[12, 14], [0, 7, 11], [3, 8, 10], [6, 7, 8], [10, 11, 12]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1173

theorem s_W5_spk_p_1175 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_902

theorem s_W5_spk_p_1176 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 14], [7, 9, 11]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_905 s_W5_spk_p_1175

theorem s_W5_spk_p_1177 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 14], [0, 7, 9, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1176

theorem s_W5_spk_p_1178 : FcLB (evalCNF [[8, 9], [11, 12], [12, 14], [6, 7, 8], [0, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1177

theorem s_W5_spk_p_1179 : FcLB (evalCNF [[11, 12], [12, 14], [3, 8, 9], [6, 7, 8], [0, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1178

theorem s_W5_spk_p_1180 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_527

theorem s_W5_spk_p_1181 : FcLB (evalCNF [[10, 11], [8, 9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_228

theorem s_W5_spk_p_1182 : FcLB (evalCNF [[10], [7, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1126

theorem s_W5_spk_p_1183 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_spk_p_1184 : FcLB (evalCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 false = [[8], [9, 11], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [9, 11], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 7 true = [[10, 11], [8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 false = [[7], [9, 10], [10, 11]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 8 true = [[10, 11], [7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 false = [[7, 8], [7, 11], [8, 10], [10, 11]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [7, 11], [8, 10], [10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 9 true = [[7, 8], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 false = [[11], [7, 8], [8, 9]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 10 true = [[7, 8], [7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 false = [[10], [7, 8], [7, 9]] := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 9, 11], [8, 9, 10]] 11 true = [[7, 8], [8, 9, 10]] := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1181) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1102) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1181) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1181)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1183) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1180) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1183) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1180)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1105) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1127)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1182) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1129)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1185 : FcLB (evalCNF [[10, 11], [6, 7, 8], [7, 9, 11], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1184 s_W5_spk_p_1115

theorem s_W5_spk_p_1186 : FcLB (evalCNF [[10, 11], [6, 7, 8], [7, 9, 11], [3, 8, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1185

theorem s_W5_spk_p_1187 : FcLB (evalCNF [[10, 11], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1186

theorem s_W5_spk_p_1188 : FcLB (evalCNF [[6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1187

theorem s_W5_spk_p_1189 : FcLB (evalCNF [[12], [7, 8], [7, 9], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_504

theorem s_W5_spk_p_1190 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_504

theorem s_W5_spk_p_1191 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [12, 14], [8, 9, 10]]) 8 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1189 s_W5_spk_p_1190

theorem s_W5_spk_p_1192 : FcLB (evalCNF [[7, 8], [7, 9], [10, 12], [12, 14], [3, 8, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1191

theorem s_W5_spk_p_1193 : FcLB (evalCNF [[7, 9], [10, 12], [12, 14], [6, 7, 8], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1192

theorem s_W5_spk_p_1194 : FcLB (evalCNF [[10, 12], [12, 14], [0, 7, 9], [6, 7, 8], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1193

theorem s_W5_spk_p_1195 : FcLB (evalCNF [[10, 11], [0, 9, 11], [3, 9, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_789

theorem s_W5_spk_p_1196 : FcLB (evalCNF [[0, 9, 11], [3, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1195

theorem s_W5_spk_p_1197 : FcLB (evalCNF [[12, 14], [0, 9, 11], [3, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1196

theorem s_W5_spk_p_1198 : FcLB (evalCNF [[12, 14], [0, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1197

theorem s_W5_spk_p_1199 : FcLB (evalCNF [[12, 14], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1198

theorem s_W5_spk_p_1200 : FcLB (evalCNF [[6, 7, 8], [8, 9, 10], [10, 11, 12], [0, 7, 9, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1143

theorem s_W5_spk_p_1201 : FcLB (evalCNF [[12, 14], [6, 7, 8], [8, 9, 10], [10, 11, 12], [0, 7, 9, 11]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1200

theorem s_W5_spk_p_1202 : FcLB (evalCNF [[6, 7, 8], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1186

theorem s_W5_spk_p_1203 : FcLB (evalCNF [[12, 14], [6, 7, 8], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1202

theorem s_W5_spk_p_1204 : FcLB (evalCNF [[8, 9], [0, 7, 9], [6, 7, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_458

theorem s_W5_spk_p_1205 : FcLB (evalCNF [[0, 7, 9], [3, 8, 9], [6, 7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1204

theorem s_W5_spk_p_1206 : FcLB (evalCNF [[3, 8, 9], [6, 7, 8], [0, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1205

theorem s_W5_spk_p_1207 : FcLB (evalCNF [[6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1206

theorem s_W5_spk_p_1208 : FcLB (evalCNF [[12], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1207

theorem s_W5_spk_p_1209 : FcLB (evalCNF [[7, 8], [7, 9, 11], [8, 9, 10], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_spk_p_1092 s_W5_spk_p_1093

theorem s_W5_spk_p_1210 : FcLB (evalCNF [[7, 8], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1209

theorem s_W5_spk_p_1211 : FcLB (evalCNF [[7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1210

theorem s_W5_spk_p_1212 : FcLB (evalCNF [[7, 8], [12, 14], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1211

set_option maxHeartbeats 4000000 in
theorem s_W5_spk_p_1213 : FcLB (evalCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]]) 13 :=
  have hn : isNormCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 0 false = [[12, 14], [6, 7, 8], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]] := rfl
  have hn0_0 : isNormCNF [[12, 14], [6, 7, 8], [7, 9, 11], [10, 11, 12], [3, 8, 9, 10]] = true := rfl
  have hr1_0 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 0 true = [[12, 14], [6, 7, 8], [10, 11, 12], [3, 8, 9, 10]] := rfl
  have hn1_0 : isNormCNF [[12, 14], [6, 7, 8], [10, 11, 12], [3, 8, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 3 false = [[12, 14], [6, 7, 8], [8, 9, 10], [10, 11, 12], [0, 7, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [6, 7, 8], [8, 9, 10], [10, 11, 12], [0, 7, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 3 true = [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 6 false = [[7, 8], [12, 14], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] := rfl
  have hr1_6 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 6 true = [[12, 14], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] := rfl
  have hn1_6 : isNormCNF [[12, 14], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] = true := rfl
  have hr0_7 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 7 false = [[6, 8], [12, 14], [0, 9, 11], [10, 11, 12], [3, 8, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [12, 14], [0, 9, 11], [10, 11, 12], [3, 8, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 7 true = [[12, 14], [10, 11, 12], [3, 8, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[12, 14], [10, 11, 12], [3, 8, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 8 false = [[6, 7], [12, 14], [3, 9, 10], [10, 11, 12], [0, 7, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [12, 14], [3, 9, 10], [10, 11, 12], [0, 7, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 8 true = [[12, 14], [10, 11, 12], [0, 7, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[12, 14], [10, 11, 12], [0, 7, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 9 false = [[12, 14], [0, 7, 11], [3, 8, 10], [6, 7, 8], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[12, 14], [0, 7, 11], [3, 8, 10], [6, 7, 8], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 9 true = [[12, 14], [6, 7, 8], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[12, 14], [6, 7, 8], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 10 false = [[11, 12], [12, 14], [3, 8, 9], [6, 7, 8], [0, 7, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[11, 12], [12, 14], [3, 8, 9], [6, 7, 8], [0, 7, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 10 true = [[12, 14], [6, 7, 8], [0, 7, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[12, 14], [6, 7, 8], [0, 7, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 11 false = [[10, 12], [12, 14], [0, 7, 9], [6, 7, 8], [3, 8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[10, 12], [12, 14], [0, 7, 9], [6, 7, 8], [3, 8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 11 true = [[12, 14], [6, 7, 8], [3, 8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[12, 14], [6, 7, 8], [3, 8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 12 false = [[14], [10, 11], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[14], [10, 11], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 12 true = [[6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 14 false = [[12], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]] := rfl
  have hn0_14 : isNormCNF [[12], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10]] = true := rfl
  have hr1_14 : restrictCNF [[12, 14], [6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] 14 true = [[6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] := rfl
  have hn1_14 : isNormCNF [[6, 7, 8], [10, 11, 12], [0, 7, 9, 11], [3, 8, 9, 10]] = true := rfl
  cnf_first_gate (vs := [0, 3, 6, 7, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km4 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km4 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km4 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1203) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km4 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1201) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn0_3 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_3 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1212) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1199)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1158) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1159) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1174) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1179) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1194) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1208) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_spk_p_1148) (fg_km2_d1 hn hr1_14 rfl (le_of_ble rfl) s_W5_spk_p_1188)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1214 : FcLB (evalCNF [[12, 14], [6, 7, 8], [0, 7, 9, 11], [3, 8, 9, 10], [4, 10, 11, 12]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1213

theorem s_W5_spk_p_1215 : FcLB (evalCNF [[7, 8], [8, 9, 10], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1093

theorem s_W5_spk_p_1216 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[8], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[8, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 false = [[7], [9], [11, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [9], [11, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 true = [[11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[8], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[8], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[7, 8], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [7, 8], [8, 9], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[7, 8], [8, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [7, 8], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [7, 8], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[7, 8], [8, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [7, 8], [8, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[7, 8], [8, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_823)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_823)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_823)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_881)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km4 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km4 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1217 : FcLB (evalCNF [[12, 13], [10, 11, 12], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_662

theorem s_W5_spk_p_1218 : FcLB (evalCNF [[8, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1219 : FcLB (evalCNF [[12, 13], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1218

theorem s_W5_spk_p_1220 : FcLB (evalCNF [[8], [12, 13], [9, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_268

theorem s_W5_spk_p_1221 : FcLB (evalCNF [[12], [7, 8], [7, 9, 11], [8, 9, 10]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1093

theorem s_W5_spk_p_1222 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1223 : FcLB (evalCNF [[7, 8], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1222

theorem s_W5_spk_p_1224 : FcLB (evalCNF [[7, 8], [10, 11], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1225 : FcLB (evalCNF [[13], [7, 8], [10, 11], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1224

theorem s_W5_spk_p_1226 : FcLB (evalCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 10 :=
  have hn : isNormCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 7 false = [[8], [12, 13], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 7 true = [[12, 13], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[12, 13], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 8 false = [[7], [9, 10], [12, 13], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [12, 13], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 8 true = [[12, 13], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 9 false = [[7, 8], [8, 10], [12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[7, 8], [8, 10], [12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 9 true = [[7, 8], [12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 10 false = [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 10 true = [[7, 8], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 11 false = [[7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]] := rfl
  have hr1_11 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 11 true = [[7, 8], [12, 13], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [12, 13], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 12 false = [[13], [7, 8], [10, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[13], [7, 8], [10, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 12 true = [[7, 8], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 13 false = [[12], [7, 8], [7, 9, 11], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 8], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 13 true = [[7, 8], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1219 rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km5 hn hn0_12 hr1_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1219 rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km5 hn hn1_13 hr1_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1219 rfl (le_of_ble rfl) s_W5_spk_p_1220)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1225 rfl (le_of_ble rfl) s_W5_spk_p_1215) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km6 hn hn0_8 hr0_8 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1223 rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1217)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1216)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1223 rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1215)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1227 : FcLB (evalCNF [[7, 8], [12, 13], [8, 9, 10], [4, 10, 11, 12], [7, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1226

theorem s_W5_spk_p_1228 : FcLB (evalCNF [[7, 8], [12, 13], [3, 8, 9, 10], [4, 10, 11, 12], [7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1227

theorem s_W5_spk_p_1229 : FcLB (evalCNF [[7, 8], [12, 13, 14], [3, 8, 9, 10], [4, 10, 11, 12], [7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1228

theorem s_W5_spk_p_1230 : FcLB (evalCNF [[6, 7, 8], [12, 13, 14], [3, 8, 9, 10], [4, 10, 11, 12], [7, 9, 11, 13]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1229

theorem s_W5_spk_p_1231 : FcLB (evalCNF [[12, 13], [10, 11, 12], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_268

theorem s_W5_spk_p_1232 : FcLB (evalCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 8 :=
  have hn : isNormCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[8], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[8, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 false = [[7], [9], [11, 12], [12, 13]] := rfl
  have hn0_8 : isNormCNF [[7], [9], [11, 12], [12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 8 true = [[11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[8], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[8], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[7, 8], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [7, 8], [8, 9], [7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [7, 8], [8, 9], [7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[7, 8], [8, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [8, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [7, 8], [8, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [7, 8], [8, 9]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[7, 8], [8, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [7, 8], [8, 9], [7, 9, 11]] := rfl
  have hr1_13 : restrictCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[7, 8], [8, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_823)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_823)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_823) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km3 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_887) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_887)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km4 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_881) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_901) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_905) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1071)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1233 : FcLB (evalCNF [[7, 8], [7, 9, 13], [8, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_393

theorem s_W5_spk_p_1234 : FcLB (evalCNF [[7, 8], [8, 9, 10], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1233

theorem s_W5_spk_p_1235 : FcLB (evalCNF [[7, 8], [10, 12], [8, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1236 : FcLB (evalCNF [[7, 8], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1235

theorem s_W5_spk_p_1237 : FcLB (evalCNF [[9, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1238 : FcLB (evalCNF [[12, 13], [8, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1237

theorem s_W5_spk_p_1239 : FcLB (evalCNF [[9, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_spk_p_1240 : FcLB (evalCNF [[7], [9, 10], [12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1239

theorem s_W5_spk_p_1241 : FcLB (evalCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]]) 10 :=
  have hn : isNormCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 7 false = [[8], [12, 13], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_7 : isNormCNF [[8], [12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 7 true = [[12, 13], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_7 : isNormCNF [[12, 13], [8, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 8 false = [[7], [9, 10], [12, 13], [10, 11, 12]] := rfl
  have hn0_8 : isNormCNF [[7], [9, 10], [12, 13], [10, 11, 12]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 8 true = [[12, 13], [10, 11, 12], [7, 9, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [10, 11, 12], [7, 9, 11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 9 false = [[7, 8], [8, 10], [12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hr1_9 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 9 true = [[7, 8], [12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 10 false = [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[7, 8], [8, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 10 true = [[7, 8], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 11 false = [[7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[7, 8], [10, 12], [12, 13], [7, 9, 13], [8, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 11 true = [[7, 8], [12, 13], [8, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [12, 13], [8, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 12 false = [[13], [7, 8], [10, 11], [8, 9, 10]] := rfl
  have hn0_12 : isNormCNF [[13], [7, 8], [10, 11], [8, 9, 10]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 12 true = [[7, 8], [8, 9, 10], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 9, 10], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 13 false = [[12], [7, 8], [7, 9, 11], [8, 9, 10]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 8], [7, 9, 11], [8, 9, 10]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [7, 9, 11, 13]] 13 true = [[7, 8], [8, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [8, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1238 rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km5 hn hn0_12 hr1_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1238 rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1220) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km6 hn hn1_7 hr1_7 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1236 rfl (le_of_ble rfl) s_W5_spk_p_1221)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1240 rfl (le_of_ble rfl) s_W5_spk_p_1231) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km6 hn hn0_8 hr0_8 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1236 rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1231)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_679) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_679)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1232)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_544) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_544)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km6 hn hn0_12 hr0_12 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1236 rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1221) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_spk_p_1234)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_spk_p_1242 : FcLB (evalCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [0, 7, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1241

theorem s_W5_spk_p_1243 : FcLB (evalCNF [[7, 8], [12, 13], [10, 11, 12], [3, 8, 9, 10], [0, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1242

theorem s_W5_spk_p_1244 : FcLB (evalCNF [[12, 13], [6, 7, 8], [10, 11, 12], [3, 8, 9, 10], [0, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1243

theorem s_W5_spk_p_1245 : FcLB (evalCNF [[6, 7, 8], [10, 11, 12], [12, 13, 14], [3, 8, 9, 10], [0, 7, 9, 11, 13]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1244

theorem s_W5_spk_p_1246 : FcLB (evalCNF [[7, 8], [12, 13], [8, 9, 10], [10, 11, 12], [0, 7, 9, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1226

theorem s_W5_spk_p_1247 : FcLB (evalCNF [[7, 8], [12, 13], [8, 9, 10], [4, 10, 11, 12], [0, 7, 9, 11, 13]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1246

theorem s_W5_spk_p_1248 : FcLB (evalCNF [[7, 8], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12], [0, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1247

theorem s_W5_spk_p_1249 : FcLB (evalCNF [[6, 7, 8], [8, 9, 10], [12, 13, 14], [4, 10, 11, 12], [0, 7, 9, 11, 13]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_spk_p_1248

end FcKernel.Certs
