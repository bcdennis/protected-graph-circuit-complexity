import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c11
import FcKernel.Certs.K5_p_c17
import FcKernel.Certs.K5_p_c21
import FcKernel.Certs.K5_p_c23
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c27
import FcKernel.Certs.K5_p_c28
import FcKernel.Certs.K5_p_c30
import FcKernel.Certs.K5_p_c31
import FcKernel.Certs.K5_p_c32
import FcKernel.Certs.K5_p_c33

namespace FcKernel.Certs

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8500 : FcLB (evalCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]]) 15 :=
  have hn : isNormCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 0 false = [[2, 12], [5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 0 true = [[2, 12], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 1 false = [[2, 12], [5, 10, 11], [0, 5, 7, 8], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[2, 12], [5, 10, 11], [0, 5, 7, 8], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 1 true = [[2, 12], [0, 5, 7, 8], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 12], [0, 5, 7, 8], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 2 false = [[12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 2 true = [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 4 false = [[2, 12], [8, 11, 14], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[2, 12], [8, 11, 14], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 4 true = [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 5 false = [[2, 12], [0, 7, 8], [1, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[2, 12], [0, 7, 8], [1, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 5 true = [[2, 12], [4, 8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12], [4, 8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 7 false = [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 7 true = [[2, 12], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 12], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 8 false = [[2, 12], [0, 5, 7], [4, 11, 14], [1, 5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[2, 12], [0, 5, 7], [4, 11, 14], [1, 5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 8 true = [[2, 12], [1, 5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 12], [1, 5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 10 false = [[2, 12], [1, 5, 11], [7, 12, 14], [0, 5, 7, 8], [4, 8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[2, 12], [1, 5, 11], [7, 12, 14], [0, 5, 7, 8], [4, 8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 10 true = [[2, 12], [0, 5, 7, 8], [4, 8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [0, 5, 7, 8], [4, 8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 11 false = [[2, 12], [1, 5, 10], [4, 8, 14], [0, 5, 7, 8], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[2, 12], [1, 5, 10], [4, 8, 14], [0, 5, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 11 true = [[2, 12], [0, 5, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [0, 5, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 12 false = [[2], [7, 10, 14], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [7, 10, 14], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 12 true = [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 14 false = [[2, 12], [4, 8, 11], [7, 10, 12], [0, 5, 7, 8], [1, 5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[2, 12], [4, 8, 11], [7, 10, 12], [0, 5, 7, 8], [1, 5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [7, 10, 12, 14]] 14 true = [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 7, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km3 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8459)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8459) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8459)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km3 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8460) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8460)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km3 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8462)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8462) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8462)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8468) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8468) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2859)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2859) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2859)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6831)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6831) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6831)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8469) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8469)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8255)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8255) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8255)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8470) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8470)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8480) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8499) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8480)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8501 : FcLB (evalCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [3, 7, 10, 12, 14]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8500

theorem s_K5_p_8502 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6163

theorem s_K5_p_8503 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8502

theorem s_K5_p_8504 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8503

theorem s_K5_p_8505 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8504

theorem s_K5_p_8506 : FcLB (evalCNF [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [3, 7, 10, 12], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8504

theorem s_K5_p_8507 : FcLB (evalCNF [[12, 13], [5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8503

theorem s_K5_p_8508 : FcLB (evalCNF [[12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8507

theorem s_K5_p_8509 : FcLB (evalCNF [[3, 7, 10], [4, 8, 11], [5, 7, 8], [1, 5, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8018

theorem s_K5_p_8510 : FcLB (evalCNF [[3, 7, 10], [4, 8, 11], [0, 5, 7, 8], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8509

theorem s_K5_p_8511 : FcLB (evalCNF [[3, 7, 10], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8510

theorem s_K5_p_8512 : FcLB (evalCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8511

theorem s_K5_p_8513 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [4, 8, 11, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8502

theorem s_K5_p_8514 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [7, 10, 12], [1, 5, 10, 11], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8513

theorem s_K5_p_8515 : FcLB (evalCNF [[2, 12, 13], [7, 10, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8514

theorem s_K5_p_8516 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [8, 11, 13], [3, 7, 10, 12]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6163

theorem s_K5_p_8517 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [8, 11, 13], [3, 7, 10, 12]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8516

theorem s_K5_p_8518 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [8, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8517

theorem s_K5_p_8519 : FcLB (evalCNF [[2, 12, 13], [8, 11, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8518

theorem s_K5_p_8520 : FcLB (evalCNF [[2, 13], [3, 7, 10], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8452

theorem s_K5_p_8521 : FcLB (evalCNF [[2, 12], [4, 8, 11], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8499

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8522 : FcLB (evalCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]]) 16 :=
  have hn : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 0 false = [[2, 12, 13], [5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 0 true = [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 1 false = [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn0_1 : isNormCNF [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr1_1 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 1 true = [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 2 false = [[12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 2 true = [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 3 false = [[2, 12, 13], [7, 10, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[2, 12, 13], [7, 10, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 3 true = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 4 false = [[2, 12, 13], [8, 11, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn0_4 : isNormCNF [[2, 12, 13], [8, 11, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 4 true = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn1_4 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr0_5 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 5 false = [[0, 7, 8], [1, 10, 11], [2, 12, 13], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 5 true = [[2, 12, 13], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 7 false = [[0, 5, 8], [2, 12, 13], [3, 10, 12], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 7 true = [[2, 12, 13], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn1_7 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 8 false = [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn0_8 : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 8 true = [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn1_8 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 10 false = [[1, 5, 11], [2, 12, 13], [3, 7, 12], [0, 5, 7, 8], [4, 8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 5, 11], [2, 12, 13], [3, 7, 12], [0, 5, 7, 8], [4, 8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 10 true = [[2, 12, 13], [0, 5, 7, 8], [4, 8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [4, 8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 11 false = [[1, 5, 10], [2, 12, 13], [4, 8, 13], [0, 5, 7, 8], [3, 7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[1, 5, 10], [2, 12, 13], [4, 8, 13], [0, 5, 7, 8], [3, 7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 11 true = [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 12 false = [[2, 13], [3, 7, 10], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [3, 7, 10], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 12 true = [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 13 false = [[2, 12], [4, 8, 11], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [4, 8, 11], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] 13 true = [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8505) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8505)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8506)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8506) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8506)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8512)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8508) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8512) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8515) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8515)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8519)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8519)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8519)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8519)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8519) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8519) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2978) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2978)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6853)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6853)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7543)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8277) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8277)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8401)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8401) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8401)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8520) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8521) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8520)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8523 : FcLB (evalCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 18 :=
  have hn : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 0 false = [[2, 12, 13], [5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 0 true = [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 1 false = [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 1 true = [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 2 false = [[12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 2 true = [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 3 false = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 3 true = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 4 false = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [8, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [8, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 4 true = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 5 false = [[0, 7, 8], [1, 10, 11], [2, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7, 8], [1, 10, 11], [2, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 5 true = [[2, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 7 false = [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 7 true = [[2, 12, 13], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 8 false = [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 8 true = [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 10 false = [[1, 5, 11], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 5, 11], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 10 true = [[2, 12, 13], [0, 5, 7, 8], [4, 8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 11 false = [[1, 5, 10], [2, 12, 13], [0, 5, 7, 8], [4, 8, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 5, 10], [2, 12, 13], [0, 5, 7, 8], [4, 8, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 11 true = [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 12 false = [[2, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 12 true = [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 13 false = [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [0, 5, 7, 8], [1, 5, 10, 11], [4, 8, 11, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 13 true = [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 14 false = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12], [4, 8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]] 14 true = [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km3 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8005) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8005)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8006) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8006)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8010) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8030) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8030)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8032) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8032) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8035) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8035) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2503) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2503)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6854)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6854) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6854)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7544)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8278)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8402)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8402) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8402)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8454)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8454) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8454)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8501) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8522) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8501)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8524 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_439

theorem s_K5_p_8525 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8524

theorem s_K5_p_8526 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8525

theorem s_K5_p_8527 : FcLB (evalCNF [[5, 7, 8], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8526

theorem s_K5_p_8528 : FcLB (evalCNF [[5, 9, 11], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8526

theorem s_K5_p_8529 : FcLB (evalCNF [[5, 7, 8], [9, 12, 13], [1, 5, 9, 11], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8525

theorem s_K5_p_8530 : FcLB (evalCNF [[9, 12, 13], [0, 5, 7, 8], [1, 5, 9, 11], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8529

theorem s_K5_p_8531 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8524

theorem s_K5_p_8532 : FcLB (evalCNF [[5, 7, 8], [7, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8531

theorem s_K5_p_8533 : FcLB (evalCNF [[7, 12, 14], [0, 5, 7, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8532

theorem s_K5_p_8534 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_439

theorem s_K5_p_8535 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8534

theorem s_K5_p_8536 : FcLB (evalCNF [[5, 7, 8], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8535

theorem s_K5_p_8537 : FcLB (evalCNF [[0, 5, 7, 8], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8536

theorem s_K5_p_8538 : FcLB (evalCNF [[5, 9], [5, 7, 8], [7, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_421

theorem s_K5_p_8539 : FcLB (evalCNF [[5, 9], [5, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8538

theorem s_K5_p_8540 : FcLB (evalCNF [[5, 9], [5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8539

theorem s_K5_p_8541 : FcLB (evalCNF [[1, 5, 9], [5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8540

theorem s_K5_p_8542 : FcLB (evalCNF [[5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8540

theorem s_K5_p_8543 : FcLB (evalCNF [[0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2518

theorem s_K5_p_8544 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8543

theorem s_K5_p_8545 : FcLB (evalCNF [[1, 5, 9], [5, 7, 8], [9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8539

theorem s_K5_p_8546 : FcLB (evalCNF [[1, 5, 9], [9, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8545

theorem s_K5_p_8547 : FcLB (evalCNF [[5, 9], [5, 7, 8], [7, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8538

theorem s_K5_p_8548 : FcLB (evalCNF [[1, 5, 9], [5, 7, 8], [7, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8547

theorem s_K5_p_8549 : FcLB (evalCNF [[1, 5, 9], [7, 12, 14], [0, 5, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8548

theorem s_K5_p_8550 : FcLB (evalCNF [[5, 9], [5, 7, 8], [8, 13, 14], [9, 12, 13], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_421

theorem s_K5_p_8551 : FcLB (evalCNF [[5, 9], [5, 7, 8], [8, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8550

theorem s_K5_p_8552 : FcLB (evalCNF [[1, 5, 9], [5, 7, 8], [8, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8551

theorem s_K5_p_8553 : FcLB (evalCNF [[1, 5, 9], [8, 13, 14], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8552

theorem s_K5_p_8554 : FcLB (evalCNF [[5, 9], [9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_403

theorem s_K5_p_8555 : FcLB (evalCNF [[5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8554

theorem s_K5_p_8556 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8074

theorem s_K5_p_8557 : FcLB (evalCNF [[1, 9], [7, 8], [9, 13], [3, 7, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2549

theorem s_K5_p_8558 : FcLB (evalCNF [[1, 9], [7, 8], [2, 9, 13], [3, 7, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8557

theorem s_K5_p_8559 : FcLB (evalCNF [[9, 13], [1, 5, 9], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8554

theorem s_K5_p_8560 : FcLB (evalCNF [[1, 5, 9], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8081

theorem s_K5_p_8561 : FcLB (evalCNF [[9], [7, 14], [8, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8064

theorem s_K5_p_8562 : FcLB (evalCNF [[5, 9], [7, 14], [8, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5432

theorem s_K5_p_8563 : FcLB (evalCNF [[2, 9], [5, 9], [7, 14], [8, 14], [5, 7, 8]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8561 s_K5_p_8562

theorem s_K5_p_8564 : FcLB (evalCNF [[2, 9], [5, 9], [8, 14], [3, 7, 14], [5, 7, 8]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8563

theorem s_K5_p_8565 : FcLB (evalCNF [[2, 9], [8, 14], [1, 5, 9], [3, 7, 14], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8564

theorem s_K5_p_8566 : FcLB (evalCNF [[5, 9], [7, 14], [2, 9, 13], [5, 7, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_403

theorem s_K5_p_8567 : FcLB (evalCNF [[7, 14], [1, 5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8566

theorem s_K5_p_8568 : FcLB (evalCNF [[5, 9], [9, 13], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_417

theorem s_K5_p_8569 : FcLB (evalCNF [[5, 9], [9, 13], [5, 7, 8], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6899 s_K5_p_8568

theorem s_K5_p_8570 : FcLB (evalCNF [[5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8569

theorem s_K5_p_8571 : FcLB (evalCNF [[1, 5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8570

theorem s_K5_p_8572 : FcLB (evalCNF [[3, 14], [5, 8], [1, 5, 9], [2, 9, 13], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6907

theorem s_K5_p_8573 : FcLB (evalCNF [[5, 9], [8, 13], [9, 13], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8574 : FcLB (evalCNF [[3, 7], [5, 9], [8, 13], [9, 13], [5, 7, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_418 s_K5_p_8573

theorem s_K5_p_8575 : FcLB (evalCNF [[7], [5, 9], [8, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6912

theorem s_K5_p_8576 : FcLB (evalCNF [[3, 7], [5, 9], [8, 13], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_419 s_K5_p_8097 s_K5_p_8575 s_K5_p_8100 s_K5_p_8103

theorem s_K5_p_8577 : FcLB (evalCNF [[3, 7], [5, 9], [8, 13], [2, 9, 13], [5, 7, 8]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8574 s_K5_p_8576

theorem s_K5_p_8578 : FcLB (evalCNF [[3, 7], [8, 13], [1, 5, 9], [2, 9, 13], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8577

theorem s_K5_p_8579 : FcLB (evalCNF [[5, 7], [13, 14], [1, 5, 9], [2, 9, 13], [3, 7, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7619

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8580 : FcLB (evalCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 12 :=
  have hn : isNormCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 1 false = [[5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 1 true = [[2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 2 false = [[9, 13], [1, 5, 9], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 13], [1, 5, 9], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 2 true = [[1, 5, 9], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 9], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 3 false = [[7, 14], [1, 5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[7, 14], [1, 5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 3 true = [[1, 5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 9], [2, 9, 13], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 5 false = [[1, 9], [7, 8], [2, 9, 13], [3, 7, 14], [8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [7, 8], [2, 9, 13], [3, 7, 14], [8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 5 true = [[2, 9, 13], [3, 7, 14], [8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 13], [3, 7, 14], [8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 7 false = [[3, 14], [5, 8], [1, 5, 9], [2, 9, 13], [8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[3, 14], [5, 8], [1, 5, 9], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 7 true = [[1, 5, 9], [2, 9, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 8 false = [[5, 7], [13, 14], [1, 5, 9], [2, 9, 13], [3, 7, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [13, 14], [1, 5, 9], [2, 9, 13], [3, 7, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 8 true = [[1, 5, 9], [2, 9, 13], [3, 7, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 9 false = [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 9 true = [[3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 13 false = [[2, 9], [8, 14], [1, 5, 9], [3, 7, 14], [5, 7, 8]] := rfl
  have hn0_13 : isNormCNF [[2, 9], [8, 14], [1, 5, 9], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 13 true = [[1, 5, 9], [3, 7, 14], [5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 9], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 14 false = [[3, 7], [8, 13], [1, 5, 9], [2, 9, 13], [5, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[3, 7], [8, 13], [1, 5, 9], [2, 9, 13], [5, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 14 true = [[1, 5, 9], [2, 9, 13], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 9], [2, 9, 13], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8556)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8555) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8556) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8556)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8559) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8560) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8560)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8571) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8571) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8571) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8571) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8571) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8567) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8571) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8578)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8565) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8558) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8578) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8558)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8565) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8572) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8578) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8572)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8565) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8579)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8579) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8578) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8579)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8565) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8578) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8111)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8565) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8565) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8578) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8565)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8581 : FcLB (evalCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [5, 7, 8], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8580

theorem s_K5_p_8582 : FcLB (evalCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [0, 5, 7, 8], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8581

theorem s_K5_p_8583 : FcLB (evalCNF [[5, 9], [9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_404

theorem s_K5_p_8584 : FcLB (evalCNF [[5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8583

theorem s_K5_p_8585 : FcLB (evalCNF [[2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8117

theorem s_K5_p_8586 : FcLB (evalCNF [[1, 9], [7, 8], [2, 9, 12], [4, 8, 14], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2555

theorem s_K5_p_8587 : FcLB (evalCNF [[9, 12], [1, 5, 9], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8583

theorem s_K5_p_8588 : FcLB (evalCNF [[1, 5, 9], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8124

theorem s_K5_p_8589 : FcLB (evalCNF [[2, 9], [5, 9], [7, 14], [4, 8, 14], [5, 7, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8563

theorem s_K5_p_8590 : FcLB (evalCNF [[2, 9], [7, 14], [1, 5, 9], [4, 8, 14], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8589

theorem s_K5_p_8591 : FcLB (evalCNF [[5, 9], [8, 14], [2, 9, 12], [5, 7, 8], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_404

theorem s_K5_p_8592 : FcLB (evalCNF [[8, 14], [1, 5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8591

theorem s_K5_p_8593 : FcLB (evalCNF [[5, 9], [7, 12], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8594 : FcLB (evalCNF [[5, 9], [9, 12], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8593

theorem s_K5_p_8595 : FcLB (evalCNF [[5, 9], [9, 12], [5, 7, 8], [7, 12, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7570 s_K5_p_8594

theorem s_K5_p_8596 : FcLB (evalCNF [[5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8595

theorem s_K5_p_8597 : FcLB (evalCNF [[1, 5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8596

theorem s_K5_p_8598 : FcLB (evalCNF [[4, 14], [5, 7], [1, 5, 9], [2, 9, 12], [7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7580

theorem s_K5_p_8599 : FcLB (evalCNF [[8], [5, 9], [7, 12], [9, 12]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8593

theorem s_K5_p_8600 : FcLB (evalCNF [[5, 9], [7, 12], [9, 12], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8601 : FcLB (evalCNF [[4, 8], [5, 9], [7, 12], [9, 12], [5, 7, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8599 s_K5_p_8600

theorem s_K5_p_8602 : FcLB (evalCNF [[5, 9], [7, 12], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8603 : FcLB (evalCNF [[8], [5, 9], [7, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7585

theorem s_K5_p_8604 : FcLB (evalCNF [[4, 8], [5, 9], [7, 12], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8602 s_K5_p_8139 s_K5_p_8603 s_K5_p_8143 s_K5_p_8147

theorem s_K5_p_8605 : FcLB (evalCNF [[4, 8], [5, 9], [7, 12], [2, 9, 12], [5, 7, 8]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8601 s_K5_p_8604

theorem s_K5_p_8606 : FcLB (evalCNF [[4, 8], [7, 12], [1, 5, 9], [2, 9, 12], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8605

theorem s_K5_p_8607 : FcLB (evalCNF [[5, 8], [12, 14], [1, 5, 9], [2, 9, 12], [4, 8, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7147

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8608 : FcLB (evalCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 12 :=
  have hn : isNormCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 1 false = [[5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 1 true = [[2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 2 false = [[9, 12], [1, 5, 9], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 12], [1, 5, 9], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 2 true = [[1, 5, 9], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 9], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 4 false = [[8, 14], [1, 5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[8, 14], [1, 5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 4 true = [[1, 5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 9], [2, 9, 12], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 5 false = [[1, 9], [7, 8], [2, 9, 12], [4, 8, 14], [7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [7, 8], [2, 9, 12], [4, 8, 14], [7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 5 true = [[2, 9, 12], [4, 8, 14], [7, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12], [4, 8, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 7 false = [[5, 8], [12, 14], [1, 5, 9], [2, 9, 12], [4, 8, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [12, 14], [1, 5, 9], [2, 9, 12], [4, 8, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 7 true = [[1, 5, 9], [2, 9, 12], [4, 8, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 8 false = [[4, 14], [5, 7], [1, 5, 9], [2, 9, 12], [7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[4, 14], [5, 7], [1, 5, 9], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 8 true = [[1, 5, 9], [2, 9, 12], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [2, 9, 12], [7, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 9 false = [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 9 true = [[4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 12 false = [[2, 9], [7, 14], [1, 5, 9], [4, 8, 14], [5, 7, 8]] := rfl
  have hn0_12 : isNormCNF [[2, 9], [7, 14], [1, 5, 9], [4, 8, 14], [5, 7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 12 true = [[1, 5, 9], [4, 8, 14], [5, 7, 8]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 9], [4, 8, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 14 false = [[4, 8], [7, 12], [1, 5, 9], [2, 9, 12], [5, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[4, 8], [7, 12], [1, 5, 9], [2, 9, 12], [5, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 14 true = [[1, 5, 9], [2, 9, 12], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 9], [2, 9, 12], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 8, 9, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8586)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8584) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8585) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8585)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8587) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8588) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8588)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8597) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8597) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8597) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8597) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8597) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8592) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8597) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8606)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8586)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8586)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8586)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8590) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8586)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8586) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8606) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8586)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8590) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8607) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8606) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8607)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8590) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8598)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8598) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8606) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8598)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8590) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8155) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8606) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8155)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8590) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8590) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8606) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8590)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8609 : FcLB (evalCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [5, 7, 8], [3, 7, 12, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8608

theorem s_K5_p_8610 : FcLB (evalCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [0, 5, 7, 8], [3, 7, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8609

theorem s_K5_p_8611 : FcLB (evalCNF [[5, 9], [7, 12], [4, 8, 13], [5, 7, 8], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_420

theorem s_K5_p_8612 : FcLB (evalCNF [[5, 9], [3, 7, 12], [4, 8, 13], [5, 7, 8], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8611

theorem s_K5_p_8613 : FcLB (evalCNF [[5, 9], [3, 7, 12], [4, 8, 13], [5, 7, 8], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8612

theorem s_K5_p_8614 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [5, 7, 8], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8613

theorem s_K5_p_8615 : FcLB (evalCNF [[3], [4, 13]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_8616 : FcLB (evalCNF [[3, 12], [4, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8615

theorem s_K5_p_8617 : FcLB (evalCNF [[9], [3, 12], [4, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8616

theorem s_K5_p_8618 : FcLB (evalCNF [[12], [4, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_8619 : FcLB (evalCNF [[9], [12], [4, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8618

theorem s_K5_p_8620 : FcLB (evalCNF [[1, 9], [3, 12], [4, 13], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_6413 s_K5_p_1964 s_K5_p_8617 s_K5_p_4458 s_K5_p_8619

theorem s_K5_p_8621 : FcLB (evalCNF [[1, 9], [3, 12], [4, 13], [2, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8620

theorem s_K5_p_8622 : FcLB (evalCNF [[1, 9], [3, 12], [4, 8, 13], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8621

theorem s_K5_p_8623 : FcLB (evalCNF [[1, 9], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8622

theorem s_K5_p_8624 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8623

theorem s_K5_p_8625 : FcLB (evalCNF [[1, 9], [0, 7, 8], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2564

theorem s_K5_p_8626 : FcLB (evalCNF [[3, 12], [5, 9], [0, 5, 8], [4, 8, 13], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7017

theorem s_K5_p_8627 : FcLB (evalCNF [[3, 12], [0, 5, 8], [1, 5, 9], [4, 8, 13], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8626

theorem s_K5_p_8628 : FcLB (evalCNF [[4, 13], [5, 9], [0, 5, 7], [3, 7, 12], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7713

theorem s_K5_p_8629 : FcLB (evalCNF [[4, 13], [0, 5, 7], [1, 5, 9], [3, 7, 12], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8628

theorem s_K5_p_8630 : FcLB (evalCNF [[5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8613

theorem s_K5_p_8631 : FcLB (evalCNF [[0, 7, 8], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2930

theorem s_K5_p_8632 : FcLB (evalCNF [[3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8631

theorem s_K5_p_8633 : FcLB (evalCNF [[1, 5], [2, 12, 13], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8173

theorem s_K5_p_8634 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [5, 7, 8], [9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8612

theorem s_K5_p_8635 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [9, 12, 13], [0, 5, 7, 8]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8634

theorem s_K5_p_8636 : FcLB (evalCNF [[3, 7], [4, 8], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8637 : FcLB (evalCNF [[5], [3, 7], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5878

theorem s_K5_p_8638 : FcLB (evalCNF [[1], [4, 8]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5876

theorem s_K5_p_8639 : FcLB (evalCNF [[1, 5], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8638

theorem s_K5_p_8640 : FcLB (evalCNF [[7], [1, 5], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8639

theorem s_K5_p_8641 : FcLB (evalCNF [[5], [7], [4, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5883

theorem s_K5_p_8642 : FcLB (evalCNF [[1, 5], [3, 7], [4, 8], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8636 s_K5_p_8121 s_K5_p_8637 s_K5_p_8640 s_K5_p_8641

theorem s_K5_p_8643 : FcLB (evalCNF [[1, 5], [3, 7], [4, 8], [0, 5, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8642

theorem s_K5_p_8644 : FcLB (evalCNF [[1, 5], [3, 7], [4, 8, 13], [0, 5, 7, 8]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8643

theorem s_K5_p_8645 : FcLB (evalCNF [[1, 5], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8644

theorem s_K5_p_8646 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8645

theorem s_K5_p_8647 : FcLB (evalCNF [[3, 7], [5, 9], [2, 9, 13], [4, 8, 13], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8577

theorem s_K5_p_8648 : FcLB (evalCNF [[3, 7], [1, 5, 9], [2, 9, 13], [4, 8, 13], [5, 7, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8647

theorem s_K5_p_8649 : FcLB (evalCNF [[3, 7], [1, 5, 9], [2, 9, 13], [4, 8, 13], [0, 5, 7, 8]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8648

theorem s_K5_p_8650 : FcLB (evalCNF [[4, 8], [5, 9], [2, 9, 12], [3, 7, 12], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8605

theorem s_K5_p_8651 : FcLB (evalCNF [[4, 8], [1, 5, 9], [2, 9, 12], [3, 7, 12], [5, 7, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8650

theorem s_K5_p_8652 : FcLB (evalCNF [[4, 8], [1, 5, 9], [2, 9, 12], [3, 7, 12], [0, 5, 7, 8]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8651

theorem s_K5_p_8653 : FcLB (evalCNF [[5, 9], [7, 12], [4, 8, 13], [5, 7, 8], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8611

theorem s_K5_p_8654 : FcLB (evalCNF [[7, 12], [1, 5, 9], [4, 8, 13], [5, 7, 8], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8653

theorem s_K5_p_8655 : FcLB (evalCNF [[7, 12], [1, 5, 9], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8654

theorem s_K5_p_8656 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [4, 8, 13], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7096

theorem s_K5_p_8657 : FcLB (evalCNF [[1, 5, 9], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8656

theorem s_K5_p_8658 : FcLB (evalCNF [[5, 9], [8, 13], [3, 7, 12], [5, 7, 8], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_420

theorem s_K5_p_8659 : FcLB (evalCNF [[5, 9], [8, 13], [3, 7, 12], [5, 7, 8], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8658

theorem s_K5_p_8660 : FcLB (evalCNF [[8, 13], [1, 5, 9], [3, 7, 12], [5, 7, 8], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8659

theorem s_K5_p_8661 : FcLB (evalCNF [[8, 13], [1, 5, 9], [3, 7, 12], [0, 5, 7, 8], [2, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8660

theorem s_K5_p_8662 : FcLB (evalCNF [[0, 5, 7], [1, 5, 9], [3, 7, 12], [2, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7695

theorem s_K5_p_8663 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [0, 5, 7, 8], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8662

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8664 : FcLB (evalCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]]) 14 :=
  have hn : isNormCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 0 false = [[1, 5, 9], [3, 7, 12], [4, 8, 13], [5, 7, 8], [2, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 0 true = [[1, 5, 9], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 1 false = [[5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 1 true = [[3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 2 false = [[1, 5, 9], [3, 7, 12], [4, 8, 13], [9, 12, 13], [0, 5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [9, 12, 13], [0, 5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 2 true = [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 3 false = [[7, 12], [1, 5, 9], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[7, 12], [1, 5, 9], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 3 true = [[1, 5, 9], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 9], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 4 false = [[8, 13], [1, 5, 9], [3, 7, 12], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[8, 13], [1, 5, 9], [3, 7, 12], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 4 true = [[1, 5, 9], [3, 7, 12], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 9], [3, 7, 12], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 5 false = [[1, 9], [0, 7, 8], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [0, 7, 8], [3, 7, 12], [4, 8, 13], [2, 9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 5 true = [[3, 7, 12], [4, 8, 13], [2, 9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 7, 12], [4, 8, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 7 false = [[3, 12], [0, 5, 8], [1, 5, 9], [4, 8, 13], [2, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[3, 12], [0, 5, 8], [1, 5, 9], [4, 8, 13], [2, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 7 true = [[1, 5, 9], [4, 8, 13], [2, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9], [4, 8, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 8 false = [[4, 13], [0, 5, 7], [1, 5, 9], [3, 7, 12], [2, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[4, 13], [0, 5, 7], [1, 5, 9], [3, 7, 12], [2, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 8 true = [[1, 5, 9], [3, 7, 12], [2, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [3, 7, 12], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 9 false = [[1, 5], [2, 12, 13], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [2, 12, 13], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 9 true = [[3, 7, 12], [4, 8, 13], [0, 5, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[3, 7, 12], [4, 8, 13], [0, 5, 7, 8]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 12 false = [[3, 7], [1, 5, 9], [2, 9, 13], [4, 8, 13], [0, 5, 7, 8]] := rfl
  have hn0_12 : isNormCNF [[3, 7], [1, 5, 9], [2, 9, 13], [4, 8, 13], [0, 5, 7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 12 true = [[1, 5, 9], [4, 8, 13], [0, 5, 7, 8]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 9], [4, 8, 13], [0, 5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 13 false = [[4, 8], [1, 5, 9], [2, 9, 12], [3, 7, 12], [0, 5, 7, 8]] := rfl
  have hn0_13 : isNormCNF [[4, 8], [1, 5, 9], [2, 9, 12], [3, 7, 12], [0, 5, 7, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] 13 true = [[1, 5, 9], [3, 7, 12], [0, 5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 9], [3, 7, 12], [0, 5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8624)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8614) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8624) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8624)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8630) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8632) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8632)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8646)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8635) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8646) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8657)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8655) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8657) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8657)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8663) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8663) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8663) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8663) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8663) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8661) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8663) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8649) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8625)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8625) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8625)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8649) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8627)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8649) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8629) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8629)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8649) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8633) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8633)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8649) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8649) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8652) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8649)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8665 : FcLB (evalCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 16 :=
  have hn : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 0 false = [[1, 5, 9], [5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 0 true = [[1, 5, 9], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 9], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 1 false = [[5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 1 true = [[0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 2 false = [[1, 5, 9], [9, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5, 9], [9, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 2 true = [[1, 5, 9], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 3 false = [[1, 5, 9], [7, 12, 14], [0, 5, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 5, 9], [7, 12, 14], [0, 5, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 3 true = [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 4 false = [[1, 5, 9], [8, 13, 14], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 5, 9], [8, 13, 14], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 4 true = [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 5 false = [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [0, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 5 true = [[2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 7 false = [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 7 true = [[1, 5, 9], [2, 9, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5, 9], [2, 9, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 8 false = [[0, 5, 7], [1, 5, 9], [4, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5, 7], [1, 5, 9], [4, 13, 14], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 8 true = [[1, 5, 9], [2, 9, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [2, 9, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 9 false = [[1, 5], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 9 true = [[0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 12 false = [[1, 5, 9], [2, 9, 13], [3, 7, 14], [0, 5, 7, 8], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 5, 9], [2, 9, 13], [3, 7, 14], [0, 5, 7, 8], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 12 true = [[1, 5, 9], [0, 5, 7, 8], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 13 false = [[1, 5, 9], [2, 9, 12], [4, 8, 14], [0, 5, 7, 8], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 5, 9], [2, 9, 12], [4, 8, 14], [0, 5, 7, 8], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 13 true = [[1, 5, 9], [0, 5, 7, 8], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 14 false = [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 5, 9], [3, 7, 12], [4, 8, 13], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] 14 true = [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 9], [0, 5, 7, 8], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8541) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8541)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8542) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8544) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8544)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8546) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8546)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8549) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8549) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8553) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8553) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2566) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2566)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6922)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6922) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6922)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7595) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7595)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8175)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8582) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8582)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8610) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8664) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8610)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8666 : FcLB (evalCNF [[7, 14], [9, 13], [5, 7, 8], [5, 9, 11], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_430

theorem s_K5_p_8667 : FcLB (evalCNF [[9, 13], [3, 7, 14], [5, 7, 8], [5, 9, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8666

theorem s_K5_p_8668 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 7, 8], [5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8667

theorem s_K5_p_8669 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8668

theorem s_K5_p_8670 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 9, 11], [0, 5, 7, 8], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8668

theorem s_K5_p_8671 : FcLB (evalCNF [[9, 13], [3, 7, 14], [5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8667

theorem s_K5_p_8672 : FcLB (evalCNF [[9, 13], [3, 7, 14], [0, 5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8671

theorem s_K5_p_8673 : FcLB (evalCNF [[3, 7, 14], [0, 5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8046

theorem s_K5_p_8674 : FcLB (evalCNF [[7, 14], [2, 9, 13], [5, 7, 8], [5, 9, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8666

theorem s_K5_p_8675 : FcLB (evalCNF [[7, 14], [2, 9, 13], [5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8674

theorem s_K5_p_8676 : FcLB (evalCNF [[7, 14], [2, 9, 13], [0, 5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8675

theorem s_K5_p_8677 : FcLB (evalCNF [[2, 9, 13], [0, 5, 7, 8], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6882

theorem s_K5_p_8678 : FcLB (evalCNF [[9, 13], [3, 7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_430

theorem s_K5_p_8679 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8678

theorem s_K5_p_8680 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [5, 7, 8], [1, 5, 9, 11], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8679

theorem s_K5_p_8681 : FcLB (evalCNF [[2, 9, 13], [3, 7, 14], [0, 5, 7, 8], [1, 5, 9, 11], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8680

theorem s_K5_p_8682 : FcLB (evalCNF [[7, 14], [5, 7, 8], [5, 9, 11], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6095

theorem s_K5_p_8683 : FcLB (evalCNF [[3, 7, 14], [5, 7, 8], [5, 9, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8682

theorem s_K5_p_8684 : FcLB (evalCNF [[2, 9], [3, 7, 14], [5, 7, 8], [5, 9, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8683

theorem s_K5_p_8685 : FcLB (evalCNF [[3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2777

theorem s_K5_p_8686 : FcLB (evalCNF [[9], [3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8685

theorem s_K5_p_8687 : FcLB (evalCNF [[3, 7, 14], [5, 9, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8683

theorem s_K5_p_8688 : FcLB (evalCNF [[2, 9], [7, 14], [5, 7, 8], [5, 9, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8682

theorem s_K5_p_8689 : FcLB (evalCNF [[2, 9], [7, 14], [5, 9, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8688

theorem s_K5_p_8690 : FcLB (evalCNF [[5, 8], [4, 8, 11], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6135

theorem s_K5_p_8691 : FcLB (evalCNF [[2, 9], [5, 8], [4, 8, 11], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8690

theorem s_K5_p_8692 : FcLB (evalCNF [[2, 9], [0, 5, 8], [4, 8, 11], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8691

theorem s_K5_p_8693 : FcLB (evalCNF [[2, 9], [0, 5, 8], [5, 9, 11], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8692

theorem s_K5_p_8694 : FcLB (evalCNF [[2, 9], [5, 9, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8693

theorem s_K5_p_8695 : FcLB (evalCNF [[3, 7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6095

theorem s_K5_p_8696 : FcLB (evalCNF [[2, 9], [3, 7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8695

theorem s_K5_p_8697 : FcLB (evalCNF [[2, 9], [3, 7, 14], [5, 9, 11], [8, 11, 14], [0, 5, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8696

theorem s_K5_p_8698 : FcLB (evalCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6964

theorem s_K5_p_8699 : FcLB (evalCNF [[2, 9], [0, 5, 7], [3, 7, 14], [4, 11, 14], [5, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7657

theorem s_K5_p_8700 : FcLB (evalCNF [[5, 11], [3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8016

theorem s_K5_p_8701 : FcLB (evalCNF [[2], [5, 11], [3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8700

theorem s_K5_p_8702 : FcLB (evalCNF [[2, 9], [5, 9], [3, 7, 14], [4, 8, 14], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8589

theorem s_K5_p_8703 : FcLB (evalCNF [[2, 9], [5, 9], [3, 7, 14], [4, 8, 14], [0, 5, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8702

theorem s_K5_p_8704 : FcLB (evalCNF [[3, 7], [4, 8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8636

theorem s_K5_p_8705 : FcLB (evalCNF [[9], [3, 7], [4, 8, 11], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8704

theorem s_K5_p_8706 : FcLB (evalCNF [[4, 8, 11], [5, 7, 8], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6173

theorem s_K5_p_8707 : FcLB (evalCNF [[3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8706

theorem s_K5_p_8708 : FcLB (evalCNF [[5, 11], [4, 8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8209

theorem s_K5_p_8709 : FcLB (evalCNF [[3, 7], [5, 11], [4, 8, 11], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8708

theorem s_K5_p_8710 : FcLB (evalCNF [[2], [3, 7], [5, 11], [4, 8, 11], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8709

theorem s_K5_p_8711 : FcLB (evalCNF [[2, 9], [4, 8, 11], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7663

theorem s_K5_p_8712 : FcLB (evalCNF [[7], [2, 9], [4, 8, 11], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8711

theorem s_K5_p_8713 : FcLB (evalCNF [[2, 9], [4, 8, 11], [5, 7, 8], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8706

theorem s_K5_p_8714 : FcLB (evalCNF [[3], [2, 9], [5, 8], [4, 8, 11], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8691

theorem s_K5_p_8715 : FcLB (evalCNF [[3, 7], [8, 11], [5, 7, 8], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6173

theorem s_K5_p_8716 : FcLB (evalCNF [[2, 9], [3, 7], [8, 11], [5, 7, 8], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8715

theorem s_K5_p_8717 : FcLB (evalCNF [[2, 9], [3, 7], [5, 7, 8], [5, 9, 11]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8718 : FcLB (evalCNF [[2, 9], [5, 7], [5, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8719 : FcLB (evalCNF [[5], [4, 11]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2155

theorem s_K5_p_8720 : FcLB (evalCNF [[4, 11], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8719

theorem s_K5_p_8721 : FcLB (evalCNF [[9], [4, 11], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8720

theorem s_K5_p_8722 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_K5_p_8723 : FcLB (evalCNF [[2, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8722

theorem s_K5_p_8724 : FcLB (evalCNF [[5], [2, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8723

theorem s_K5_p_8725 : FcLB (evalCNF [[2, 9], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8724

theorem s_K5_p_8726 : FcLB (evalCNF [[11], [2, 9], [5, 7]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8725

theorem s_K5_p_8727 : FcLB (evalCNF [[11], [5, 7]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_364

theorem s_K5_p_8728 : FcLB (evalCNF [[9], [11], [5, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8727

theorem s_K5_p_8729 : FcLB (evalCNF [[2, 9], [4, 11], [5, 7], [5, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_7959 s_K5_p_8718 s_K5_p_8721 s_K5_p_8726 s_K5_p_8728

theorem s_K5_p_8730 : FcLB (evalCNF [[2, 9], [3, 7], [4, 11], [5, 7], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8729

theorem s_K5_p_8731 : FcLB (evalCNF [[4, 8], [5, 9], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8732 : FcLB (evalCNF [[3, 7], [5, 9], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8733 : FcLB (evalCNF [[4], [5, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6438

theorem s_K5_p_8734 : FcLB (evalCNF [[4, 8], [5, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8733

theorem s_K5_p_8735 : FcLB (evalCNF [[7], [4, 8], [5, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8734

theorem s_K5_p_8736 : FcLB (evalCNF [[3], [5, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6438

theorem s_K5_p_8737 : FcLB (evalCNF [[3, 7], [5, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8736

theorem s_K5_p_8738 : FcLB (evalCNF [[8], [3, 7], [5, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8737

theorem s_K5_p_8739 : FcLB (evalCNF [[8], [5, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6438

theorem s_K5_p_8740 : FcLB (evalCNF [[7], [8], [5, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8739

theorem s_K5_p_8741 : FcLB (evalCNF [[3, 7], [4, 8], [5, 9], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8731 s_K5_p_8732 s_K5_p_8735 s_K5_p_8738 s_K5_p_8740

theorem s_K5_p_8742 : FcLB (evalCNF [[2, 9], [3, 7], [4, 8], [5, 9], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8741

theorem s_K5_p_8743 : FcLB (evalCNF [[3, 7], [7, 8], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8744 : FcLB (evalCNF [[9], [3, 7], [7, 8], [8, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8743

theorem s_K5_p_8745 : FcLB (evalCNF [[3, 7], [7, 8], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8746 : FcLB (evalCNF [[2, 9], [3, 7], [7, 8], [8, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8744 s_K5_p_8745

theorem s_K5_p_8747 : FcLB (evalCNF [[2, 9], [3, 7], [7, 8], [9, 11], [4, 8, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8746

theorem s_K5_p_8748 : FcLB (evalCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]]) 10 :=
  have hn : isNormCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 2 false = [[9], [3, 7], [4, 8, 11], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[9], [3, 7], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 2 true = [[3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] := rfl
  have hr0_3 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 3 false = [[7], [2, 9], [4, 8, 11], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[7], [2, 9], [4, 8, 11], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 3 true = [[2, 9], [4, 8, 11], [5, 7, 8], [5, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 9], [4, 8, 11], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 4 false = [[2, 9], [3, 7], [8, 11], [5, 7, 8], [5, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[2, 9], [3, 7], [8, 11], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 4 true = [[2, 9], [3, 7], [5, 7, 8], [5, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 9], [3, 7], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 5 false = [[2, 9], [3, 7], [7, 8], [9, 11], [4, 8, 11]] := rfl
  have hn0_5 : isNormCNF [[2, 9], [3, 7], [7, 8], [9, 11], [4, 8, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 5 true = [[2, 9], [3, 7], [4, 8, 11]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [3, 7], [4, 8, 11]] = true := rfl
  have hr0_7 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 7 false = [[3], [2, 9], [5, 8], [4, 8, 11], [5, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[3], [2, 9], [5, 8], [4, 8, 11], [5, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 7 true = [[2, 9], [4, 8, 11], [5, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 9], [4, 8, 11], [5, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 8 false = [[2, 9], [3, 7], [4, 11], [5, 7], [5, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[2, 9], [3, 7], [4, 11], [5, 7], [5, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 8 true = [[2, 9], [3, 7], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [3, 7], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 9 false = [[2], [3, 7], [5, 11], [4, 8, 11], [5, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[2], [3, 7], [5, 11], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 9 true = [[3, 7], [4, 8, 11], [5, 7, 8]] := rfl
  have hn1_9 : isNormCNF [[3, 7], [4, 8, 11], [5, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 11 false = [[2, 9], [3, 7], [4, 8], [5, 9], [5, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[2, 9], [3, 7], [4, 8], [5, 9], [5, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [3, 7], [4, 8, 11], [5, 7, 8], [5, 9, 11]] 11 true = [[2, 9], [3, 7], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [3, 7], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8710) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8705) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8707) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8707)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8713) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8713) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8713) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_8713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8713) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8713) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8713)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8712) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8713) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8713)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8717) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8717) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8717) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8717) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8717)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8716) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8717) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8742)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8730) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8710) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8747) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8742) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8747)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8730) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8710) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8714) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8742) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8714)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8730) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8730) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_8710) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_8730)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8730) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8730) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8742) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8730)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8710) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8710) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8742) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8710)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8749 : FcLB (evalCNF [[2, 9], [3, 7], [4, 8, 11], [5, 9, 11], [0, 5, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8748

end FcKernel.Certs
