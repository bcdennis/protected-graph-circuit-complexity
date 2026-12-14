import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c9

namespace FcKernel.Certs

theorem s_K5_p_2500 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12], [8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2499

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2501 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  have hn : isNormCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 0 false = [[7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 0 true = [[1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 1 false = [[10, 11], [0, 7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 1 true = [[0, 7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 2 false = [[12, 13], [0, 7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 2 true = [[0, 7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 false = [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 true = [[1, 10, 11], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10, 11], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[1, 10, 11], [2, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10, 11], [2, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[0, 7, 8], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7, 8], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[0, 7, 8], [2, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7, 8], [2, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[0, 7, 8], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[0, 7, 8], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[0, 7, 8], [1, 10, 11], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2269) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2271) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2271)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2272) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2273) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2273)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2417) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2434) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2434)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1466) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2500) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1466)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1944)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1944) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2500) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1944)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2346) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2500) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2346)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2414) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2500) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2414)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2466)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2466) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2500) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2466)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2497) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2500) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2497)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2502 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2501

theorem s_K5_p_2503 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2502

theorem s_K5_p_2504 : FcLB (evalCNF [[7, 8], [9, 11], [7, 12, 14], [9, 12, 13], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_272

theorem s_K5_p_2505 : FcLB (evalCNF [[7, 8], [9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2504

theorem s_K5_p_2506 : FcLB (evalCNF [[7, 8], [9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2505

theorem s_K5_p_2507 : FcLB (evalCNF [[7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2506

theorem s_K5_p_2508 : FcLB (evalCNF [[9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1076

theorem s_K5_p_2509 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2508

theorem s_K5_p_2510 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2509

theorem s_K5_p_2511 : FcLB (evalCNF [[1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2510

theorem s_K5_p_2512 : FcLB (evalCNF [[0, 8], [1, 9, 11], [3, 12, 14], [9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1584

theorem s_K5_p_2513 : FcLB (evalCNF [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2512

theorem s_K5_p_2514 : FcLB (evalCNF [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2035

theorem s_K5_p_2515 : FcLB (evalCNF [[9, 11], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2506

theorem s_K5_p_2516 : FcLB (evalCNF [[7, 8], [2, 12, 13], [7, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2266

theorem s_K5_p_2517 : FcLB (evalCNF [[7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2516

theorem s_K5_p_2518 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2517

theorem s_K5_p_2519 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2518

theorem s_K5_p_2520 : FcLB (evalCNF [[0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2519

theorem s_K5_p_2521 : FcLB (evalCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2346

theorem s_K5_p_2522 : FcLB (evalCNF [[1, 11], [0, 7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2521

theorem s_K5_p_2523 : FcLB (evalCNF [[7, 8], [7, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1242

theorem s_K5_p_2524 : FcLB (evalCNF [[7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2523

theorem s_K5_p_2525 : FcLB (evalCNF [[1, 9], [7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2524

theorem s_K5_p_2526 : FcLB (evalCNF [[3, 12, 14], [4, 13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1969

theorem s_K5_p_2527 : FcLB (evalCNF [[1, 9], [3, 12, 14], [4, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2526

theorem s_K5_p_2528 : FcLB (evalCNF [[1, 9], [3, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2527

theorem s_K5_p_2529 : FcLB (evalCNF [[1, 9], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2528

theorem s_K5_p_2530 : FcLB (evalCNF [[0, 8], [1, 9], [3, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1528

theorem s_K5_p_2531 : FcLB (evalCNF [[0, 7], [1, 9], [4, 13, 14], [9, 12, 13], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2012

theorem s_K5_p_2532 : FcLB (evalCNF [[7, 8], [7, 14], [4, 8, 14]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_25

theorem s_K5_p_2533 : FcLB (evalCNF [[7, 8], [3, 7, 14], [4, 8, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2532

theorem s_K5_p_2534 : FcLB (evalCNF [[0, 7, 8], [3, 7, 14], [4, 8, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2533

theorem s_K5_p_2535 : FcLB (evalCNF [[0, 7, 8], [3, 7, 14], [4, 8, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2534

theorem s_K5_p_2536 : FcLB (evalCNF [[0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2535

theorem s_K5_p_2537 : FcLB (evalCNF [[9], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2536

theorem s_K5_p_2538 : FcLB (evalCNF [[0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2524

theorem s_K5_p_2539 : FcLB (evalCNF [[12, 13], [0, 7, 8], [7, 12, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1165 s_K5_p_388

theorem s_K5_p_2540 : FcLB (evalCNF [[12, 13], [0, 7, 8], [7, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2539

theorem s_K5_p_2541 : FcLB (evalCNF [[12, 13], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2540

theorem s_K5_p_2542 : FcLB (evalCNF [[1], [12, 13], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2541

theorem s_K5_p_2543 : FcLB (evalCNF [[1, 9], [7, 8], [7, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2523

theorem s_K5_p_2544 : FcLB (evalCNF [[1, 9], [0, 7, 8], [7, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2543

theorem s_K5_p_2545 : FcLB (evalCNF [[7, 8], [8, 13, 14], [9, 12, 13], [3, 7, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1242

theorem s_K5_p_2546 : FcLB (evalCNF [[1, 9], [7, 8], [8, 13, 14], [9, 12, 13], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2545

theorem s_K5_p_2547 : FcLB (evalCNF [[1, 9], [0, 7, 8], [8, 13, 14], [9, 12, 13], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2546

theorem s_K5_p_2548 : FcLB (evalCNF [[7, 8], [7, 14], [9, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_2549 : FcLB (evalCNF [[1, 9], [7, 8], [7, 14], [9, 13], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_34 s_K5_p_2548

theorem s_K5_p_2550 : FcLB (evalCNF [[1, 9], [7, 8], [7, 14], [9, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2549

theorem s_K5_p_2551 : FcLB (evalCNF [[1, 9], [7, 8], [9, 13], [3, 7, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2550

theorem s_K5_p_2552 : FcLB (evalCNF [[1, 9], [9, 13], [0, 7, 8], [3, 7, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2551

theorem s_K5_p_2553 : FcLB (evalCNF [[7, 8], [8, 14], [9, 12], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_243

theorem s_K5_p_2554 : FcLB (evalCNF [[1, 9], [7, 8], [8, 14], [9, 12], [7, 12, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_747 s_K5_p_2553

theorem s_K5_p_2555 : FcLB (evalCNF [[1, 9], [7, 8], [9, 12], [4, 8, 14], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2554

theorem s_K5_p_2556 : FcLB (evalCNF [[1, 9], [7, 8], [9, 12], [4, 8, 14], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2555

theorem s_K5_p_2557 : FcLB (evalCNF [[1, 9], [9, 12], [0, 7, 8], [4, 8, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2556

theorem s_K5_p_2558 : FcLB (evalCNF [[7, 8], [7, 12], [8, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2559 : FcLB (evalCNF [[1, 9], [7, 8], [7, 12], [8, 13], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_406 s_K5_p_2558

theorem s_K5_p_2560 : FcLB (evalCNF [[9], [7, 12], [8, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1225

theorem s_K5_p_2561 : FcLB (evalCNF [[1, 9], [7, 12], [8, 13], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_407 s_K5_p_1513 s_K5_p_2560 s_K5_p_1519 s_K5_p_1520

theorem s_K5_p_2562 : FcLB (evalCNF [[1, 9], [7, 12], [8, 13], [0, 7, 8], [9, 12, 13]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2559 s_K5_p_2561

theorem s_K5_p_2563 : FcLB (evalCNF [[1, 9], [7, 12], [0, 7, 8], [4, 8, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2562

theorem s_K5_p_2564 : FcLB (evalCNF [[1, 9], [0, 7, 8], [3, 7, 12], [4, 8, 13], [9, 12, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2563

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2565 : FcLB (evalCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 13 :=
  have hn : isNormCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 0 false = [[1, 9], [7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 0 true = [[1, 9], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 1 false = [[9], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 1 true = [[0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 3 false = [[1, 9], [0, 7, 8], [7, 12, 14], [9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 9], [0, 7, 8], [7, 12, 14], [9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 3 true = [[1, 9], [0, 7, 8], [9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [0, 7, 8], [9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 4 false = [[1, 9], [0, 7, 8], [8, 13, 14], [9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 9], [0, 7, 8], [8, 13, 14], [9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 4 true = [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 7 false = [[0, 8], [1, 9], [3, 12, 14], [9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 9], [3, 12, 14], [9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 7 true = [[1, 9], [9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 8 false = [[0, 7], [1, 9], [4, 13, 14], [9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 9], [4, 13, 14], [9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 8 true = [[1, 9], [9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 9 false = [[1], [12, 13], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [12, 13], [0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 9 true = [[0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 12 false = [[1, 9], [9, 13], [0, 7, 8], [3, 7, 14], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [9, 13], [0, 7, 8], [3, 7, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 12 true = [[1, 9], [0, 7, 8], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [0, 7, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 13 false = [[1, 9], [9, 12], [0, 7, 8], [4, 8, 14], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [9, 12], [0, 7, 8], [4, 8, 14], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 13 true = [[1, 9], [0, 7, 8], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [0, 7, 8], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 14 false = [[1, 9], [0, 7, 8], [3, 7, 12], [4, 8, 13], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 9], [0, 7, 8], [3, 7, 12], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [0, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 14 true = [[1, 9], [0, 7, 8], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [0, 7, 8], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 7, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2525) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2529) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2529)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2538)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2537) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2538) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2538)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2544) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2544) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2547)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2547) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2547) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2530)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2530) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2530)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2531)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2531) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2531)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2542) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2542)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2552) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2552)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2557) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2564) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2557)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2566 : FcLB (evalCNF [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2565

theorem s_K5_p_2567 : FcLB (evalCNF [[7, 8], [1, 9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2505

theorem s_K5_p_2568 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2567

theorem s_K5_p_2569 : FcLB (evalCNF [[7, 8], [9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2504

theorem s_K5_p_2570 : FcLB (evalCNF [[7, 8], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2569

theorem s_K5_p_2571 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2570

theorem s_K5_p_2572 : FcLB (evalCNF [[7, 8], [9, 11], [9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_272

theorem s_K5_p_2573 : FcLB (evalCNF [[7, 8], [9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2572

theorem s_K5_p_2574 : FcLB (evalCNF [[7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2573

theorem s_K5_p_2575 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2574

theorem s_K5_p_2576 : FcLB (evalCNF [[7, 8], [7, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_37

theorem s_K5_p_2577 : FcLB (evalCNF [[7, 8], [7, 14], [2, 9, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2303

theorem s_K5_p_2578 : FcLB (evalCNF [[1, 9], [7, 8], [7, 14], [2, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2549

theorem s_K5_p_2579 : FcLB (evalCNF [[7, 8], [7, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_37

theorem s_K5_p_2580 : FcLB (evalCNF [[7, 8], [7, 14], [1, 9, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2304

theorem s_K5_p_2581 : FcLB (evalCNF [[7, 8], [7, 14], [9, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_2582 : FcLB (evalCNF [[2, 9], [7, 8], [7, 14], [9, 11], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_35 s_K5_p_2581

theorem s_K5_p_2583 : FcLB (evalCNF [[2, 9], [7, 8], [7, 14], [1, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2582

theorem s_K5_p_2584 : FcLB (evalCNF [[9, 11], [2, 9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_2585 : FcLB (evalCNF [[1, 9, 11], [2, 9, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2584

theorem s_K5_p_2586 : FcLB (evalCNF [[7], [1, 9, 11], [2, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2585

theorem s_K5_p_2587 : FcLB (evalCNF [[1, 9, 11], [2, 9, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1763

theorem s_K5_p_2588 : FcLB (evalCNF [[7], [1, 9, 11], [2, 9, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1763

theorem s_K5_p_2589 : FcLB (evalCNF [[9, 11], [11, 13], [2, 9, 13]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_2590 : FcLB (evalCNF [[11, 13], [1, 9, 11], [2, 9, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2589

theorem s_K5_p_2591 : FcLB (evalCNF [[7], [11, 13], [1, 9, 11], [2, 9, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2590

theorem s_K5_p_2592 : FcLB (evalCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 1 false = [[7, 8], [7, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hr1_1 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 1 true = [[7, 8], [7, 14], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [7, 14], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 2 false = [[7, 8], [7, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[7, 8], [7, 14], [9, 13], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 2 true = [[7, 8], [7, 14], [1, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[7, 8], [7, 14], [1, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 7 false = [[8], [14], [1, 9, 11], [2, 9, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [14], [1, 9, 11], [2, 9, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 7 true = [[1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 8 false = [[7], [1, 9, 11], [2, 9, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 9, 11], [2, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 8 true = [[7, 14], [1, 9, 11], [2, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 14], [1, 9, 11], [2, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 9 false = [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 9 true = [[7, 8], [7, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [7, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 11 false = [[1, 9], [7, 8], [7, 14], [2, 9, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [7, 8], [7, 14], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 11 true = [[7, 8], [7, 14], [2, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [7, 14], [2, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 13 false = [[2, 9], [7, 8], [7, 14], [1, 9, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 9], [7, 8], [7, 14], [1, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 13 true = [[7, 8], [7, 14], [1, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [7, 14], [1, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 14 false = [[7], [1, 9, 11], [2, 9, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [1, 9, 11], [2, 9, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [8, 11, 13, 14]] 14 true = [[7, 8], [1, 9, 11], [2, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [1, 9, 11], [2, 9, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 7, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2577)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2576) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2577) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2577)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2580) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2580) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2580) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2580) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2580) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2579) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2580) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2580)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_7 hr0_7 hr1_8 hr1_7 rfl (Or.inr ⟨rfl, hn1_8, rfl⟩) (Or.inr ⟨rfl, hn0_7, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2585) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2587) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2587) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2587) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2587) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2587)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2588) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_7 hr0_7 hr1_14 hr1_7 rfl (Or.inr ⟨rfl, hn1_14, rfl⟩) (Or.inr ⟨rfl, hn0_7, rfl⟩) rfl (le_of_ble rfl) s_K5_p_1763) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2587) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2587)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2586) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2588) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_8 hr1_8 hr1_14 hr0_8 rfl (Or.inr ⟨rfl, hn1_14, rfl⟩) (Or.inr ⟨rfl, hn1_8, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2591)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2319) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2588) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2319)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2578) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2588) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2578)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2583) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2588) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2583)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2593 : FcLB (evalCNF [[7, 8], [7, 14], [1, 9, 11], [2, 9, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2592

theorem s_K5_p_2594 : FcLB (evalCNF [[7, 8], [1, 9, 11], [2, 9, 13], [3, 7, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2593

theorem s_K5_p_2595 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [2, 9, 13], [3, 7, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2594

theorem s_K5_p_2596 : FcLB (evalCNF [[7, 8], [9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_266

theorem s_K5_p_2597 : FcLB (evalCNF [[7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2596

theorem s_K5_p_2598 : FcLB (evalCNF [[9, 11], [9, 12], [7, 12, 14], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1547 s_K5_p_1548

theorem s_K5_p_2599 : FcLB (evalCNF [[9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2598

theorem s_K5_p_2600 : FcLB (evalCNF [[1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2599

theorem s_K5_p_2601 : FcLB (evalCNF [[0, 8], [12, 14], [1, 9, 11], [2, 9, 12], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1740

theorem s_K5_p_2602 : FcLB (evalCNF [[0, 7], [11, 14], [1, 9, 11], [2, 9, 12], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2027

theorem s_K5_p_2603 : FcLB (evalCNF [[9, 11], [0, 7, 8], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2596

theorem s_K5_p_2604 : FcLB (evalCNF [[0, 7, 8], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2326

theorem s_K5_p_2605 : FcLB (evalCNF [[1, 9], [7, 8], [8, 14], [2, 9, 12], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2554

theorem s_K5_p_2606 : FcLB (evalCNF [[1, 9], [8, 14], [0, 7, 8], [2, 9, 12], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2605

theorem s_K5_p_2607 : FcLB (evalCNF [[7, 8], [9, 12], [1, 9, 11], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_266

theorem s_K5_p_2608 : FcLB (evalCNF [[9, 12], [0, 7, 8], [1, 9, 11], [7, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2607

theorem s_K5_p_2609 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2333

theorem s_K5_p_2610 : FcLB (evalCNF [[2, 9], [7, 14], [0, 7, 8], [1, 9, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2583

theorem s_K5_p_2611 : FcLB (evalCNF [[7, 8], [7, 12], [8, 11], [9, 11], [2, 9, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_265

theorem s_K5_p_2612 : FcLB (evalCNF [[7, 8], [7, 12], [8, 11], [1, 9, 11], [2, 9, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2611

theorem s_K5_p_2613 : FcLB (evalCNF [[7, 12], [8, 11], [0, 7, 8], [1, 9, 11], [2, 9, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2612

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2614 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]]) 12 :=
  have hn : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 0 false = [[7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 0 true = [[1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 1 false = [[9, 11], [0, 7, 8], [2, 9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 7, 8], [2, 9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 1 true = [[0, 7, 8], [2, 9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 2 false = [[9, 12], [0, 7, 8], [1, 9, 11], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 12], [0, 7, 8], [1, 9, 11], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 2 true = [[0, 7, 8], [1, 9, 11], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 9, 11], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 7 false = [[0, 8], [12, 14], [1, 9, 11], [2, 9, 12], [8, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [12, 14], [1, 9, 11], [2, 9, 12], [8, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 7 true = [[1, 9, 11], [2, 9, 12], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [2, 9, 12], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 8 false = [[0, 7], [11, 14], [1, 9, 11], [2, 9, 12], [7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [11, 14], [1, 9, 11], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 8 true = [[1, 9, 11], [2, 9, 12], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 11], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 9 false = [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 9 true = [[0, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 11 false = [[1, 9], [8, 14], [0, 7, 8], [2, 9, 12], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [8, 14], [0, 7, 8], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 11 true = [[0, 7, 8], [2, 9, 12], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7, 8], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 12 false = [[2, 9], [7, 14], [0, 7, 8], [1, 9, 11], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 9], [7, 14], [0, 7, 8], [1, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 12 true = [[0, 7, 8], [1, 9, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 14 false = [[7, 12], [8, 11], [0, 7, 8], [1, 9, 11], [2, 9, 12]] := rfl
  have hn0_14 : isNormCNF [[7, 12], [8, 11], [0, 7, 8], [1, 9, 11], [2, 9, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [8, 11, 14]] 14 true = [[0, 7, 8], [1, 9, 11], [2, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2597) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2600) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2600)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2603) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2604) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2604)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2609) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2609) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2609) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2609) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2609)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2609) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2608) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2609) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2609)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2610) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2601)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2601) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2613) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2601)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2610) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2602) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2613) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2602)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2610) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2613) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2341)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2610) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2606)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2606) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2613) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2606)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2610) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2610) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2613) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2610)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2615 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [7, 12, 14], [4, 8, 11, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2614

theorem s_K5_p_2616 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [3, 7, 12, 14], [4, 8, 11, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2615

theorem s_K5_p_2617 : FcLB (evalCNF [[7, 8], [9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_267

theorem s_K5_p_2618 : FcLB (evalCNF [[7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2617

theorem s_K5_p_2619 : FcLB (evalCNF [[1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1555

theorem s_K5_p_2620 : FcLB (evalCNF [[0, 7], [9, 11], [11, 13], [3, 7, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2031

theorem s_K5_p_2621 : FcLB (evalCNF [[0, 7], [11, 13], [1, 9, 11], [3, 7, 12], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2620

theorem s_K5_p_2622 : FcLB (evalCNF [[9, 11], [0, 7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2617

theorem s_K5_p_2623 : FcLB (evalCNF [[7, 8], [7, 12], [8, 11, 13], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2289 s_K5_p_2342

theorem s_K5_p_2624 : FcLB (evalCNF [[7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2623

theorem s_K5_p_2625 : FcLB (evalCNF [[0, 7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2624

theorem s_K5_p_2626 : FcLB (evalCNF [[7], [12, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_336

theorem s_K5_p_2627 : FcLB (evalCNF [[7, 8], [12, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2626

theorem s_K5_p_2628 : FcLB (evalCNF [[11], [7, 8], [12, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2627

theorem s_K5_p_2629 : FcLB (evalCNF [[1, 11], [7, 8], [12, 13], [8, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_917 s_K5_p_1561 s_K5_p_2628 s_K5_p_1565 s_K5_p_1569

theorem s_K5_p_2630 : FcLB (evalCNF [[1, 11], [7, 8], [12, 13], [3, 7, 12], [8, 11, 13]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2290 s_K5_p_2629

theorem s_K5_p_2631 : FcLB (evalCNF [[1, 11], [12, 13], [0, 7, 8], [3, 7, 12], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2630

theorem s_K5_p_2632 : FcLB (evalCNF [[1, 9], [8, 13], [0, 7, 8], [3, 7, 12], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2562

theorem s_K5_p_2633 : FcLB (evalCNF [[7, 8], [7, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_267

theorem s_K5_p_2634 : FcLB (evalCNF [[7, 12], [0, 7, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2633

theorem s_K5_p_2635 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1574

theorem s_K5_p_2636 : FcLB (evalCNF [[7, 8], [9, 11], [9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_30

theorem s_K5_p_2637 : FcLB (evalCNF [[3, 7], [7, 8], [9, 11], [9, 13], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_36 s_K5_p_2636

theorem s_K5_p_2638 : FcLB (evalCNF [[3, 7], [7, 8], [9, 13], [1, 9, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2637

theorem s_K5_p_2639 : FcLB (evalCNF [[3, 7], [9, 13], [0, 7, 8], [1, 9, 11], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2638

theorem s_K5_p_2640 : FcLB (evalCNF [[7, 8], [8, 11], [9, 11], [9, 12], [3, 7, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_265

theorem s_K5_p_2641 : FcLB (evalCNF [[7, 8], [8, 11], [9, 12], [1, 9, 11], [3, 7, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2640

theorem s_K5_p_2642 : FcLB (evalCNF [[8, 11], [9, 12], [0, 7, 8], [1, 9, 11], [3, 7, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2641

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2643 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 0 false = [[7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 0 true = [[1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 1 false = [[9, 11], [0, 7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 1 true = [[0, 7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [3, 7, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 3 false = [[7, 12], [0, 7, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[7, 12], [0, 7, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 3 true = [[0, 7, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 7, 8], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 7 false = [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [3, 12], [1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 7 true = [[1, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 8 false = [[0, 7], [11, 13], [1, 9, 11], [3, 7, 12], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [11, 13], [1, 9, 11], [3, 7, 12], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 8 true = [[1, 9, 11], [3, 7, 12], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 11], [3, 7, 12], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 9 false = [[1, 11], [12, 13], [0, 7, 8], [3, 7, 12], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [12, 13], [0, 7, 8], [3, 7, 12], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 9 true = [[0, 7, 8], [3, 7, 12], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [3, 7, 12], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 11 false = [[1, 9], [8, 13], [0, 7, 8], [3, 7, 12], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [8, 13], [0, 7, 8], [3, 7, 12], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 11 true = [[0, 7, 8], [3, 7, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 7, 8], [3, 7, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 12 false = [[3, 7], [9, 13], [0, 7, 8], [1, 9, 11], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3, 7], [9, 13], [0, 7, 8], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 12 true = [[0, 7, 8], [1, 9, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 9, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 13 false = [[8, 11], [9, 12], [0, 7, 8], [1, 9, 11], [3, 7, 12]] := rfl
  have hn0_13 : isNormCNF [[8, 11], [9, 12], [0, 7, 8], [1, 9, 11], [3, 7, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [8, 11, 13], [9, 12, 13]] 13 true = [[0, 7, 8], [1, 9, 11], [3, 7, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 7, 8, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2619)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2619)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2619)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2619)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2619)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2618) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2619) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2619)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2622) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2625) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2625)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2635) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2635) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2635) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2635) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2635) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2634) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2635) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2635)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2639) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1583) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2642) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1583)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2639) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2621)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2621) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2642) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2621)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2639) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2631) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2642) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2631)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2639) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2632) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2642) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2632)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2639) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2639) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2642) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2639)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2644 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [9, 12, 13], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2643

theorem s_K5_p_2645 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [2, 9, 12, 13], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2644

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2646 : FcLB (evalCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 0 false = [[7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 0 true = [[1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 1 false = [[9, 11], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 11], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 1 true = [[0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 2 false = [[0, 7, 8], [1, 9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7, 8], [1, 9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 2 true = [[0, 7, 8], [1, 9, 11], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 3 false = [[0, 7, 8], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 7, 8], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 3 true = [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 4 false = [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 4 true = [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 7 false = [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 9, 11], [3, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 7 true = [[1, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 8 false = [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 8 true = [[1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 9 false = [[1, 11], [0, 7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 11], [0, 7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 9 true = [[0, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 11 false = [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 11 true = [[0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 12 false = [[0, 7, 8], [1, 9, 11], [2, 9, 13], [3, 7, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 13], [3, 7, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 12 true = [[0, 7, 8], [1, 9, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 9, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 13 false = [[0, 7, 8], [1, 9, 11], [2, 9, 12], [3, 7, 12, 14], [4, 8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12], [3, 7, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 13 true = [[0, 7, 8], [1, 9, 11], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 14 false = [[0, 7, 8], [1, 9, 11], [3, 7, 12], [2, 9, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7, 8], [1, 9, 11], [3, 7, 12], [2, 9, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]] 14 true = [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7, 8], [1, 9, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2507) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2511) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2511)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2515) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2520) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2520)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2568) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2568)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2571) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2571) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2575) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2575) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2513) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2513)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2514)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2514) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2514)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2522) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2522)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2566)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2595) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2595)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2616) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2645) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2616)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2647 : FcLB (evalCNF [[7, 8], [9, 10], [9, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_756

theorem s_K5_p_2648 : FcLB (evalCNF [[7, 8], [9, 10], [9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2647

theorem s_K5_p_2649 : FcLB (evalCNF [[7, 8], [9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2648

theorem s_K5_p_2650 : FcLB (evalCNF [[7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2649

theorem s_K5_p_2651 : FcLB (evalCNF [[9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1085

theorem s_K5_p_2652 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2651

theorem s_K5_p_2653 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2652

theorem s_K5_p_2654 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2653

theorem s_K5_p_2655 : FcLB (evalCNF [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1626

theorem s_K5_p_2656 : FcLB (evalCNF [[0, 7], [1, 9, 10], [4, 13, 14], [9, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2101

theorem s_K5_p_2657 : FcLB (evalCNF [[0, 7], [1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2656

theorem s_K5_p_2658 : FcLB (evalCNF [[9, 10], [0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2649

theorem s_K5_p_2659 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2518

theorem s_K5_p_2660 : FcLB (evalCNF [[0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2659

theorem s_K5_p_2661 : FcLB (evalCNF [[1, 10], [0, 7, 8], [2, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2414

theorem s_K5_p_2662 : FcLB (evalCNF [[1, 10], [0, 7, 8], [2, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2661

theorem s_K5_p_2663 : FcLB (evalCNF [[7, 8], [1, 9, 10], [9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2648

theorem s_K5_p_2664 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2663

theorem s_K5_p_2665 : FcLB (evalCNF [[7, 8], [9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2647

theorem s_K5_p_2666 : FcLB (evalCNF [[7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2665

theorem s_K5_p_2667 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2666

theorem s_K5_p_2668 : FcLB (evalCNF [[7, 8], [9, 10], [8, 13, 14], [9, 12, 13], [3, 7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_756

theorem s_K5_p_2669 : FcLB (evalCNF [[7, 8], [9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2668

theorem s_K5_p_2670 : FcLB (evalCNF [[7, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2669

theorem s_K5_p_2671 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2670

theorem s_K5_p_2672 : FcLB (evalCNF [[7, 8], [9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_58

theorem s_K5_p_2673 : FcLB (evalCNF [[7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2672

theorem s_K5_p_2674 : FcLB (evalCNF [[9, 10], [9, 13], [7, 10, 14], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1609 s_K5_p_1639

theorem s_K5_p_2675 : FcLB (evalCNF [[9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2674

theorem s_K5_p_2676 : FcLB (evalCNF [[1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2675

theorem s_K5_p_2677 : FcLB (evalCNF [[0, 8], [10, 14], [1, 9, 10], [2, 9, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1613

theorem s_K5_p_2678 : FcLB (evalCNF [[0, 7], [13, 14], [1, 9, 10], [2, 9, 13], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2123

theorem s_K5_p_2679 : FcLB (evalCNF [[9, 10], [0, 7, 8], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2672

theorem s_K5_p_2680 : FcLB (evalCNF [[0, 7, 8], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2378

theorem s_K5_p_2681 : FcLB (evalCNF [[1, 9], [7, 14], [0, 7, 8], [2, 9, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2578

theorem s_K5_p_2682 : FcLB (evalCNF [[7, 8], [9, 13], [1, 9, 10], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_58

theorem s_K5_p_2683 : FcLB (evalCNF [[9, 13], [0, 7, 8], [1, 9, 10], [7, 10, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2682

theorem s_K5_p_2684 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2384

theorem s_K5_p_2685 : FcLB (evalCNF [[7, 8], [8, 14], [9, 10], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_745

theorem s_K5_p_2686 : FcLB (evalCNF [[2, 9], [7, 8], [8, 14], [9, 10], [7, 10, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_748 s_K5_p_2685

theorem s_K5_p_2687 : FcLB (evalCNF [[2, 9], [7, 8], [8, 14], [1, 9, 10], [7, 10, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2686

theorem s_K5_p_2688 : FcLB (evalCNF [[2, 9], [8, 14], [0, 7, 8], [1, 9, 10], [7, 10, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2687

theorem s_K5_p_2689 : FcLB (evalCNF [[7, 8], [7, 10], [8, 13], [9, 10], [2, 9, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_57

theorem s_K5_p_2690 : FcLB (evalCNF [[7, 8], [7, 10], [8, 13], [1, 9, 10], [2, 9, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2689

theorem s_K5_p_2691 : FcLB (evalCNF [[7, 10], [8, 13], [0, 7, 8], [1, 9, 10], [2, 9, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2690

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2692 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 0 false = [[7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 0 true = [[1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 1 false = [[9, 10], [0, 7, 8], [2, 9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 7, 8], [2, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 1 true = [[0, 7, 8], [2, 9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 2 false = [[9, 13], [0, 7, 8], [1, 9, 10], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 13], [0, 7, 8], [1, 9, 10], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 2 true = [[0, 7, 8], [1, 9, 10], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 9, 10], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 7 false = [[0, 8], [10, 14], [1, 9, 10], [2, 9, 13], [8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [10, 14], [1, 9, 10], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 7 true = [[1, 9, 10], [2, 9, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 8 false = [[0, 7], [13, 14], [1, 9, 10], [2, 9, 13], [7, 10, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [13, 14], [1, 9, 10], [2, 9, 13], [7, 10, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 8 true = [[1, 9, 10], [2, 9, 13], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [2, 9, 13], [7, 10, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 9 false = [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 9 true = [[0, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 10 false = [[1, 9], [7, 14], [0, 7, 8], [2, 9, 13], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [7, 14], [0, 7, 8], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 10 true = [[0, 7, 8], [2, 9, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7, 8], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 13 false = [[2, 9], [8, 14], [0, 7, 8], [1, 9, 10], [7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 9], [8, 14], [0, 7, 8], [1, 9, 10], [7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 13 true = [[0, 7, 8], [1, 9, 10], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 9, 10], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 14 false = [[7, 10], [8, 13], [0, 7, 8], [1, 9, 10], [2, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 10], [8, 13], [0, 7, 8], [1, 9, 10], [2, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [8, 13, 14]] 14 true = [[0, 7, 8], [1, 9, 10], [2, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 9, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2676)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2673) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2676) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2676)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2679) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2680) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2680)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2684) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2684) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2684) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2684) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2684)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2684) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2688)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2683) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2684) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2684)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2688) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2677) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2691) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2677)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2688) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2678) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2691) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2678)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2688) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2691) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2393)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2688) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2681) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2691) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2681)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2688) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2688) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2691) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2688)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2693 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [7, 10, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2692

theorem s_K5_p_2694 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [3, 7, 10, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2693

theorem s_K5_p_2695 : FcLB (evalCNF [[7, 8], [8, 14], [9, 10], [2, 9, 12], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_750

theorem s_K5_p_2696 : FcLB (evalCNF [[7, 8], [8, 14], [2, 9, 12], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2394

theorem s_K5_p_2697 : FcLB (evalCNF [[7, 8], [8, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_750

theorem s_K5_p_2698 : FcLB (evalCNF [[7, 8], [8, 14], [1, 9, 10], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2395

theorem s_K5_p_2699 : FcLB (evalCNF [[9, 10], [2, 9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_2700 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2699

theorem s_K5_p_2701 : FcLB (evalCNF [[8], [1, 9, 10], [2, 9, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2700

theorem s_K5_p_2702 : FcLB (evalCNF [[1, 9, 10], [2, 9, 12], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2240

theorem s_K5_p_2703 : FcLB (evalCNF [[8], [1, 9, 10], [2, 9, 12], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2240

theorem s_K5_p_2704 : FcLB (evalCNF [[9, 10], [10, 12], [2, 9, 12]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_2705 : FcLB (evalCNF [[10, 12], [1, 9, 10], [2, 9, 12]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2704

theorem s_K5_p_2706 : FcLB (evalCNF [[8], [10, 12], [1, 9, 10], [2, 9, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2705

theorem s_K5_p_2707 : FcLB (evalCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 1 false = [[7, 8], [8, 14], [9, 10], [2, 9, 12], [7, 10, 12, 14]] := rfl
  have hr1_1 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 1 true = [[7, 8], [8, 14], [2, 9, 12], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [8, 14], [2, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 2 false = [[7, 8], [8, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[7, 8], [8, 14], [9, 12], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 2 true = [[7, 8], [8, 14], [1, 9, 10], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[7, 8], [8, 14], [1, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 7 false = [[8], [1, 9, 10], [2, 9, 12], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 9, 10], [2, 9, 12], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 7 true = [[8, 14], [1, 9, 10], [2, 9, 12]] := rfl
  have hn1_7 : isNormCNF [[8, 14], [1, 9, 10], [2, 9, 12]] = true := rfl
  have hr0_8 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 8 false = [[7], [14], [1, 9, 10], [2, 9, 12]] := rfl
  have hn0_8 : isNormCNF [[7], [14], [1, 9, 10], [2, 9, 12]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 8 true = [[1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 9 false = [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 9 true = [[7, 8], [8, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 8], [8, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 10 false = [[1, 9], [7, 8], [8, 14], [2, 9, 12], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [7, 8], [8, 14], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 10 true = [[7, 8], [8, 14], [2, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [8, 14], [2, 9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 12 false = [[2, 9], [7, 8], [8, 14], [1, 9, 10], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 9], [7, 8], [8, 14], [1, 9, 10], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 12 true = [[7, 8], [8, 14], [1, 9, 10]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 14], [1, 9, 10]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 14 false = [[8], [1, 9, 10], [2, 9, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[8], [1, 9, 10], [2, 9, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [8, 14], [1, 9, 10], [2, 9, 12], [7, 10, 12, 14]] 14 true = [[7, 8], [1, 9, 10], [2, 9, 12]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [1, 9, 10], [2, 9, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 7, 8, 9, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2696)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2695) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2696) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2696)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2698) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2698) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2698) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2698) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2698)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2698) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2697) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2698) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2698)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_7 hr1_7 hr0_8 hr0_7 rfl (Or.inr ⟨rfl, hn0_8, rfl⟩) (Or.inr ⟨rfl, hn1_7, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2700) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2701) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2703) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_7 hr1_7 hr1_14 hr0_7 rfl (Or.inr ⟨rfl, hn1_14, rfl⟩) (Or.inr ⟨rfl, hn1_7, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2706)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2702) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2702)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2702) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2702)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2702) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2702)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2703) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_8 hr0_8 hr1_14 hr1_8 rfl (Or.inr ⟨rfl, hn1_14, rfl⟩) (Or.inr ⟨rfl, hn0_8, rfl⟩) rfl (le_of_ble rfl) s_K5_p_2240) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2702) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2702)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2408)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2408) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2703) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2408)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2605)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2605) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2703) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2605)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2687) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2703) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2687)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2708 : FcLB (evalCNF [[7, 8], [1, 9, 10], [2, 9, 12], [4, 8, 14], [7, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2707

theorem s_K5_p_2709 : FcLB (evalCNF [[7, 8], [1, 9, 10], [2, 9, 12], [4, 8, 14], [3, 7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2708

theorem s_K5_p_2710 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12], [4, 8, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2709

theorem s_K5_p_2711 : FcLB (evalCNF [[7, 8], [9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_751

theorem s_K5_p_2712 : FcLB (evalCNF [[7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2711

theorem s_K5_p_2713 : FcLB (evalCNF [[1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2074

theorem s_K5_p_2714 : FcLB (evalCNF [[0, 8], [9, 10], [10, 12], [4, 8, 13], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1622

theorem s_K5_p_2715 : FcLB (evalCNF [[0, 8], [10, 12], [1, 9, 10], [4, 8, 13], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2714

theorem s_K5_p_2716 : FcLB (evalCNF [[9, 10], [0, 7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2711

theorem s_K5_p_2717 : FcLB (evalCNF [[7, 8], [8, 13], [7, 10, 12], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2361 s_K5_p_2410

theorem s_K5_p_2718 : FcLB (evalCNF [[7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2717

theorem s_K5_p_2719 : FcLB (evalCNF [[0, 7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2718

theorem s_K5_p_2720 : FcLB (evalCNF [[10], [7, 8], [12, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2627

theorem s_K5_p_2721 : FcLB (evalCNF [[1, 10], [7, 8], [12, 13], [7, 10, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_920 s_K5_p_2080 s_K5_p_2720 s_K5_p_2083 s_K5_p_2086

theorem s_K5_p_2722 : FcLB (evalCNF [[1, 10], [7, 8], [12, 13], [4, 8, 13], [7, 10, 12]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2362 s_K5_p_2721

theorem s_K5_p_2723 : FcLB (evalCNF [[1, 10], [12, 13], [0, 7, 8], [4, 8, 13], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2722

theorem s_K5_p_2724 : FcLB (evalCNF [[7, 8], [8, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_751

theorem s_K5_p_2725 : FcLB (evalCNF [[8, 13], [0, 7, 8], [1, 9, 10], [7, 10, 12], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2724

theorem s_K5_p_2726 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [7, 10, 12], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2091

theorem s_K5_p_2727 : FcLB (evalCNF [[8], [9, 10], [9, 12], [10, 12]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_2728 : FcLB (evalCNF [[7, 8], [9, 10], [9, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2727

theorem s_K5_p_2729 : FcLB (evalCNF [[4, 8], [7, 8], [9, 10], [9, 12], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_749 s_K5_p_2728

theorem s_K5_p_2730 : FcLB (evalCNF [[4, 8], [7, 8], [9, 12], [1, 9, 10], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2729

theorem s_K5_p_2731 : FcLB (evalCNF [[4, 8], [9, 12], [0, 7, 8], [1, 9, 10], [7, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2730

theorem s_K5_p_2732 : FcLB (evalCNF [[7, 8], [7, 10], [9, 10], [9, 13], [4, 8, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_57

theorem s_K5_p_2733 : FcLB (evalCNF [[7, 8], [7, 10], [9, 13], [1, 9, 10], [4, 8, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2732

theorem s_K5_p_2734 : FcLB (evalCNF [[7, 10], [9, 13], [0, 7, 8], [1, 9, 10], [4, 8, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2733

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2735 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 0 false = [[7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 0 true = [[1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 1 false = [[9, 10], [0, 7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 1 true = [[0, 7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [4, 8, 13], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 4 false = [[8, 13], [0, 7, 8], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[8, 13], [0, 7, 8], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 4 true = [[0, 7, 8], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 7, 8], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 7 false = [[0, 8], [10, 12], [1, 9, 10], [4, 8, 13], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [10, 12], [1, 9, 10], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 7 true = [[1, 9, 10], [4, 8, 13], [9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 8 false = [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 8 true = [[1, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 9 false = [[1, 10], [12, 13], [0, 7, 8], [4, 8, 13], [7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [12, 13], [0, 7, 8], [4, 8, 13], [7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 9 true = [[0, 7, 8], [4, 8, 13], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [4, 8, 13], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 10 false = [[1, 9], [7, 12], [0, 7, 8], [4, 8, 13], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [7, 12], [0, 7, 8], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 10 true = [[0, 7, 8], [4, 8, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 7, 8], [4, 8, 13], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 12 false = [[7, 10], [9, 13], [0, 7, 8], [1, 9, 10], [4, 8, 13]] := rfl
  have hn0_12 : isNormCNF [[7, 10], [9, 13], [0, 7, 8], [1, 9, 10], [4, 8, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 12 true = [[0, 7, 8], [1, 9, 10], [4, 8, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 13 false = [[4, 8], [9, 12], [0, 7, 8], [1, 9, 10], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[4, 8], [9, 12], [0, 7, 8], [1, 9, 10], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [7, 10, 12], [9, 12, 13]] 13 true = [[0, 7, 8], [1, 9, 10], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 9, 10], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 7, 8, 9, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2712) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2713) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2713)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2716) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2719) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2719)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2726) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2726) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2726) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2726) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2726) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2725) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2726) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2731)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2734) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2715) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2731) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2715)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2734) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2100) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2731) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2100)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2734) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2723)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2723) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2731) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2723)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2734) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2563)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2563) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2731) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2563)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2734) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2734) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2731) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2734)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2736 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [9, 12, 13], [3, 7, 10, 12]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2735

theorem s_K5_p_2737 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [2, 9, 12, 13], [3, 7, 10, 12]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2736

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2738 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]]) 16 :=
  have hn : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 0 false = [[7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 0 true = [[1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 1 false = [[9, 10], [0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10], [0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 1 true = [[0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 2 false = [[0, 7, 8], [1, 9, 10], [9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7, 8], [1, 9, 10], [9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 2 true = [[0, 7, 8], [1, 9, 10], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 3 false = [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 3 true = [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 4 false = [[0, 7, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 7, 8], [1, 9, 10], [8, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 4 true = [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 7 false = [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 9, 10], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 7 true = [[1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 8 false = [[0, 7], [1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 8 true = [[1, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 9 false = [[1, 10], [0, 7, 8], [2, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [0, 7, 8], [2, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 9 true = [[0, 7, 8], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7, 8], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 10 false = [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 10 true = [[0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 12 false = [[0, 7, 8], [1, 9, 10], [2, 9, 13], [3, 7, 10, 14], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 13], [3, 7, 10, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 12 true = [[0, 7, 8], [1, 9, 10], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 13 false = [[0, 7, 8], [1, 9, 10], [2, 9, 12], [4, 8, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12], [4, 8, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 13 true = [[0, 7, 8], [1, 9, 10], [3, 7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 9, 10], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 14 false = [[0, 7, 8], [1, 9, 10], [4, 8, 13], [2, 9, 12, 13], [3, 7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[0, 7, 8], [1, 9, 10], [4, 8, 13], [2, 9, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13], [4, 8, 13, 14], [3, 7, 10, 12, 14]] 14 true = [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7, 8], [1, 9, 10], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2650) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2654) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2654)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2658) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2660) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2660)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_2664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2664) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2664)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2667)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2667) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_2667) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2671) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2671) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2655) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2655)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2657) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2657)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2662)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2662)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2662)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2662) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2662)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2566)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2694)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2694) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2694)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2710) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2737) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2710)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2739 : FcLB (evalCNF [[7, 8], [9, 13], [7, 10, 14], [9, 10, 11], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_65

theorem s_K5_p_2740 : FcLB (evalCNF [[7, 8], [9, 13], [9, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2739

theorem s_K5_p_2741 : FcLB (evalCNF [[7, 8], [2, 9, 13], [9, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2740

theorem s_K5_p_2742 : FcLB (evalCNF [[7, 8], [2, 9, 13], [1, 9, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2741

theorem s_K5_p_2743 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [9, 10, 11], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1078

theorem s_K5_p_2744 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2743

theorem s_K5_p_2745 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2744

theorem s_K5_p_2746 : FcLB (evalCNF [[2, 9, 13], [1, 9, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2745

theorem s_K5_p_2747 : FcLB (evalCNF [[0, 8], [2, 9, 13], [3, 10, 14], [9, 10, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1719

theorem s_K5_p_2748 : FcLB (evalCNF [[0, 8], [2, 9, 13], [3, 10, 14], [1, 9, 10, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2747

theorem s_K5_p_2749 : FcLB (evalCNF [[0, 7], [2, 9, 13], [1, 9, 10, 11], [3, 7, 10, 14], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2179

end FcKernel.Certs
