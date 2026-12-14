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

namespace FcKernel.Certs

theorem s_K5_p_2250 : FcLB (evalCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [2, 9, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2100

theorem s_K5_p_2251 : FcLB (evalCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [1, 9, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2225

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2252 : FcLB (evalCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]]) 13 :=
  have hn : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 0 false = [[7], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_0 : isNormCNF [[7], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 0 true = [[4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 1 false = [[0, 7], [4, 11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12], [9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 1 true = [[0, 7], [4, 11, 13], [7, 10, 12], [2, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12], [2, 9, 12, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 2 false = [[0, 7], [4, 11, 13], [7, 10, 12], [9, 12, 13], [1, 9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12], [9, 12, 13], [1, 9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 2 true = [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 4 false = [[0, 7], [11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 4 true = [[0, 7], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 7 false = [[0], [10, 12], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[0], [10, 12], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 7 true = [[4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 9 false = [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13], [7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13], [7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 9 true = [[0, 7], [4, 11, 13], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 10 false = [[0, 7], [7, 12], [1, 9, 11], [4, 11, 13], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [7, 12], [1, 9, 11], [4, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 10 true = [[0, 7], [4, 11, 13], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [4, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 11 false = [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [2, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [4, 13], [1, 9, 10], [7, 10, 12], [2, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 11 true = [[0, 7], [7, 10, 12], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [7, 10, 12], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 12 false = [[0, 7], [7, 10], [2, 9, 13], [4, 11, 13], [1, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [7, 10], [2, 9, 13], [4, 11, 13], [1, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 12 true = [[0, 7], [4, 11, 13], [1, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [4, 11, 13], [1, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 13 false = [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [1, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [4, 11], [2, 9, 12], [7, 10, 12], [1, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] 13 true = [[0, 7], [7, 10, 12], [1, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [7, 10, 12], [1, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 7, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2230) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2232) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2232)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2235) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2235)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_2243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2237) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2237) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2243) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2243) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2243) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2243) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2243) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_2239) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2243) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2234) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2234)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2249)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2249) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2249)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2034)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2250) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2250)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2178) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2251) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2178)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2253 : FcLB (evalCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]]) 15 :=
  have hn : isNormCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 0 false = [[7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 0 true = [[1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 1 false = [[0, 7], [9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 7], [9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 1 true = [[0, 7], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 2 false = [[0, 7], [9, 12, 13], [1, 9, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [9, 12, 13], [1, 9, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 2 true = [[0, 7], [1, 9, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [1, 9, 10, 11], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 4 false = [[0, 7], [11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 7], [11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 4 true = [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 7 false = [[0], [10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0], [10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 7 true = [[1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 9 false = [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 7], [1, 10, 11], [2, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 9 true = [[0, 7], [4, 11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [4, 11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 10 false = [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 7], [1, 9, 11], [7, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 10 true = [[0, 7], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 11 false = [[0, 7], [1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [1, 9, 10], [4, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 11 true = [[0, 7], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 12 false = [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 7], [2, 9, 13], [7, 10, 14], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 12 true = [[0, 7], [1, 9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7], [1, 9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 13 false = [[0, 7], [2, 9, 12], [4, 11, 14], [1, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 7], [2, 9, 12], [4, 11, 14], [1, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 13 true = [[0, 7], [1, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7], [1, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 14 false = [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 7], [4, 11, 13], [7, 10, 12], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14]] 14 true = [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km3 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km3 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km3 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1789)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1789) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1789)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1788)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1788) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1788)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1791)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1791) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1791)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1800)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1800) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1800) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1812) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1812)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1945) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1945)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2035) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2035)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2102) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2102)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2179) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2179)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2227) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2252) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2227)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2254 : FcLB (evalCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]]) 16 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2253

theorem s_K5_p_2255 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1117

theorem s_K5_p_2256 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2255

theorem s_K5_p_2257 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [2, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2256

theorem s_K5_p_2258 : FcLB (evalCNF [[0, 7, 8], [9, 12, 13], [1, 9, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2256

theorem s_K5_p_2259 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2255

theorem s_K5_p_2260 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2259

theorem s_K5_p_2261 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [9, 12, 13], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1117

theorem s_K5_p_2262 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 15 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2261

theorem s_K5_p_2263 : FcLB (evalCNF [[0, 7, 8], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2262

theorem s_K5_p_2264 : FcLB (evalCNF [[7, 8], [10, 11], [12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_924

theorem s_K5_p_2265 : FcLB (evalCNF [[7, 8], [10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2264

theorem s_K5_p_2266 : FcLB (evalCNF [[7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1165 s_K5_p_246

theorem s_K5_p_2267 : FcLB (evalCNF [[7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2266

theorem s_K5_p_2268 : FcLB (evalCNF [[7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2267

theorem s_K5_p_2269 : FcLB (evalCNF [[7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2265 s_K5_p_2268

theorem s_K5_p_2270 : FcLB (evalCNF [[10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1301

theorem s_K5_p_2271 : FcLB (evalCNF [[1, 10, 11], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2270

theorem s_K5_p_2272 : FcLB (evalCNF [[10, 11], [0, 7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2265 s_K5_p_2270

theorem s_K5_p_2273 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2268

theorem s_K5_p_2274 : FcLB (evalCNF [[1, 11], [7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2267

theorem s_K5_p_2275 : FcLB (evalCNF [[2, 12, 13], [7, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_388

theorem s_K5_p_2276 : FcLB (evalCNF [[2, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2275

theorem s_K5_p_2277 : FcLB (evalCNF [[1, 11], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2276

theorem s_K5_p_2278 : FcLB (evalCNF [[1], [7, 8], [12, 13], [7, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1165

theorem s_K5_p_2279 : FcLB (evalCNF [[1, 11], [12, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2280 : FcLB (evalCNF [[7], [1, 11], [12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2279

theorem s_K5_p_2281 : FcLB (evalCNF [[1], [12, 13], [12, 14]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1005

theorem s_K5_p_2282 : FcLB (evalCNF [[1, 11], [12, 13], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2281

theorem s_K5_p_2283 : FcLB (evalCNF [[8], [1, 11], [12, 13], [12, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2282

theorem s_K5_p_2284 : FcLB (evalCNF [[1, 11], [12, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1561

theorem s_K5_p_2285 : FcLB (evalCNF [[1, 11], [7, 8], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2286 : FcLB (evalCNF [[1, 11], [7, 8], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2285

theorem s_K5_p_2287 : FcLB (evalCNF [[1, 11], [7, 8], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2288 : FcLB (evalCNF [[12], [1, 11], [7, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2287

theorem s_K5_p_2289 : FcLB (evalCNF [[7, 8], [7, 12], [12, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2290 : FcLB (evalCNF [[1, 11], [7, 8], [7, 12], [12, 13], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_916 s_K5_p_2289

theorem s_K5_p_2291 : FcLB (evalCNF [[1], [12, 13], [7, 12, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1156

theorem s_K5_p_2292 : FcLB (evalCNF [[1, 11], [12, 13], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2291

theorem s_K5_p_2293 : FcLB (evalCNF [[1], [7, 8], [7, 14]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1157

theorem s_K5_p_2294 : FcLB (evalCNF [[1, 11], [7, 8], [7, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2293

theorem s_K5_p_2295 : FcLB (evalCNF [[13], [1, 11], [7, 8], [7, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2294

theorem s_K5_p_2296 : FcLB (evalCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 1 false = [[11], [7, 8], [12, 13], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[11], [7, 8], [12, 13], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 1 true = [[7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 7 false = [[8], [1, 11], [12, 13], [12, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 11], [12, 13], [12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 7 true = [[1, 11], [12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 11], [12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 8 false = [[7], [1, 11], [12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 11], [12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 8 true = [[1, 11], [12, 13], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [12, 13], [7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 11 false = [[1], [7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 11 true = [[7, 8], [12, 13], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [12, 13], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 12 false = [[13], [1, 11], [7, 8], [7, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [1, 11], [7, 8], [7, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 12 true = [[1, 11], [7, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 13 false = [[12], [1, 11], [7, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 11], [7, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 13 true = [[1, 11], [7, 8], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [7, 8], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 14 false = [[1, 11], [7, 8], [7, 12], [12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 11], [7, 8], [7, 12], [12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]] 14 true = [[1, 11], [7, 8], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [7, 8], [12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 7, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1166) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1166) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1166) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1166) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1166) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_271) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1166) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1166)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km5 hn hn1_8 hr0_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2283 rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2284)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2284)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2283 rfl (le_of_ble rfl) s_K5_p_2284) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2286) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2284)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2288) (fg_km5 hn hn1_13 hr0_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2283 rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2284)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km4 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2284) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2284)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km5 hn hn0_12 hr1_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2292 rfl (le_of_ble rfl) s_K5_p_2280) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2288) (fg_km5 hn hn1_13 hr1_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2292 rfl (le_of_ble rfl) s_K5_p_2280)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2280) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2288) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2278)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2288) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2295 rfl (le_of_ble rfl) s_K5_p_2286) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2286) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km4 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2286) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2286)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2288) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2288) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2290)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2297 : FcLB (evalCNF [[1, 11], [12, 13], [0, 7, 8], [7, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2296

theorem s_K5_p_2298 : FcLB (evalCNF [[1, 11], [7, 8], [7, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_245

theorem s_K5_p_2299 : FcLB (evalCNF [[1, 11], [0, 7, 8], [7, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2298

theorem s_K5_p_2300 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2267

theorem s_K5_p_2301 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2266

theorem s_K5_p_2302 : FcLB (evalCNF [[1], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2301

theorem s_K5_p_2303 : FcLB (evalCNF [[2, 13], [7, 8], [7, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_32

theorem s_K5_p_2304 : FcLB (evalCNF [[1, 11], [7, 8], [7, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_32

theorem s_K5_p_2305 : FcLB (evalCNF [[1, 11], [2, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2306 : FcLB (evalCNF [[1, 11], [2, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2305

theorem s_K5_p_2307 : FcLB (evalCNF [[7], [1, 11], [2, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1823

theorem s_K5_p_2308 : FcLB (evalCNF [[2, 13], [7, 8], [7, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_2309 : FcLB (evalCNF [[1], [2, 13], [7, 8], [7, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2308

theorem s_K5_p_2310 : FcLB (evalCNF [[1, 11], [7, 8], [7, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_26

theorem s_K5_p_2311 : FcLB (evalCNF [[2], [1, 11], [7, 8], [7, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2310

theorem s_K5_p_2312 : FcLB (evalCNF [[7], [1, 11], [2, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2305

theorem s_K5_p_2313 : FcLB (evalCNF [[1], [2, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1422

theorem s_K5_p_2314 : FcLB (evalCNF [[1, 11], [2, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2313

theorem s_K5_p_2315 : FcLB (evalCNF [[14], [1, 11], [2, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2314

theorem s_K5_p_2316 : FcLB (evalCNF [[8], [14], [1, 11], [2, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2315

theorem s_K5_p_2317 : FcLB (evalCNF [[1], [2, 13], [7, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1843

theorem s_K5_p_2318 : FcLB (evalCNF [[1, 11], [2, 13], [7, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2317

theorem s_K5_p_2319 : FcLB (evalCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 1 false = [[11], [2, 13], [7, 8], [7, 14]] := rfl
  have hn0_1 : isNormCNF [[11], [2, 13], [7, 8], [7, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 1 true = [[2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 2 false = [[13], [1, 11], [7, 8], [7, 14]] := rfl
  have hn0_2 : isNormCNF [[13], [1, 11], [7, 8], [7, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 2 true = [[1, 11], [7, 8], [7, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 11], [7, 8], [7, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 7 false = [[8], [14], [1, 11], [2, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [14], [1, 11], [2, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 7 true = [[1, 11], [2, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 11], [2, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 8 false = [[7], [1, 11], [2, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 11], [2, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 8 true = [[1, 11], [2, 13], [7, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [2, 13], [7, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 11 false = [[1], [2, 13], [7, 8], [7, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [2, 13], [7, 8], [7, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 11 true = [[2, 13], [7, 8], [7, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [7, 8], [7, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 13 false = [[2], [1, 11], [7, 8], [7, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [1, 11], [7, 8], [7, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 13 true = [[1, 11], [7, 8], [7, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [7, 8], [7, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 14 false = [[7], [1, 11], [2, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [1, 11], [2, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [2, 13], [7, 8], [7, 14], [8, 11, 13, 14]] 14 true = [[1, 11], [2, 13], [7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [2, 13], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 7, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2303)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2303)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2312) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2303) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2303)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2312) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2304) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2304)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km5 hn hn1_8 hr0_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2316 rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2306)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2306)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2306)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2312) (fg_km5 hn hn1_14 hr0_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2316 rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2306) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2306)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2307) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2312) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2318 rfl (le_of_ble rfl) s_K5_p_2307)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2309)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2309) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2312) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2309)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2311) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2312) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2311)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2320 : FcLB (evalCNF [[1, 11], [2, 13], [7, 14], [0, 7, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2319

theorem s_K5_p_2321 : FcLB (evalCNF [[2, 12], [7, 8], [7, 12, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_244

theorem s_K5_p_2322 : FcLB (evalCNF [[1, 11], [2, 12], [7, 8], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2321

theorem s_K5_p_2323 : FcLB (evalCNF [[1, 11], [2, 12], [7, 12, 14], [8, 11, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2324 : FcLB (evalCNF [[2, 12], [0, 7, 8], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1830

theorem s_K5_p_2325 : FcLB (evalCNF [[11], [2, 12], [0, 7, 8], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2324

theorem s_K5_p_2326 : FcLB (evalCNF [[2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2321

theorem s_K5_p_2327 : FcLB (evalCNF [[2, 12], [7, 8], [8, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_243

theorem s_K5_p_2328 : FcLB (evalCNF [[2, 12], [8, 14], [0, 7, 8], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2327

theorem s_K5_p_2329 : FcLB (evalCNF [[1], [2, 12], [8, 14], [0, 7, 8], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2328

theorem s_K5_p_2330 : FcLB (evalCNF [[1, 11], [0, 7, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1351

theorem s_K5_p_2331 : FcLB (evalCNF [[12], [1, 11], [0, 7, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2330

theorem s_K5_p_2332 : FcLB (evalCNF [[1, 11], [7, 8], [7, 12, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_244

theorem s_K5_p_2333 : FcLB (evalCNF [[1, 11], [0, 7, 8], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2332

theorem s_K5_p_2334 : FcLB (evalCNF [[1, 11], [7, 14], [0, 7, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2310

theorem s_K5_p_2335 : FcLB (evalCNF [[2], [1, 11], [7, 14], [0, 7, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2334

theorem s_K5_p_2336 : FcLB (evalCNF [[2, 12], [7, 8], [7, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2337 : FcLB (evalCNF [[11], [2, 12], [7, 8], [7, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2336

theorem s_K5_p_2338 : FcLB (evalCNF [[2, 12], [7, 8], [7, 12], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2339 : FcLB (evalCNF [[1, 11], [2, 12], [7, 8], [7, 12], [8, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2337 s_K5_p_2338

theorem s_K5_p_2340 : FcLB (evalCNF [[1, 11], [2, 12], [7, 12], [8, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2339

theorem s_K5_p_2341 : FcLB (evalCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]]) 10 :=
  have hn : isNormCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 0 false = [[1, 11], [2, 12], [7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 0 true = [[1, 11], [2, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 11], [2, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 1 false = [[11], [2, 12], [0, 7, 8], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[11], [2, 12], [0, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 1 true = [[2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 2 false = [[12], [1, 11], [0, 7, 8], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [1, 11], [0, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 2 true = [[1, 11], [0, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 11], [0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 7 false = [[0, 8], [1, 11], [2, 12], [12, 14], [8, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 11], [2, 12], [12, 14], [8, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 7 true = [[1, 11], [2, 12], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 11], [2, 12], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 8 false = [[0, 7], [1, 11], [2, 12], [11, 14], [7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 11], [2, 12], [11, 14], [7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 8 true = [[1, 11], [2, 12], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [2, 12], [7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 11 false = [[1], [2, 12], [8, 14], [0, 7, 8], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [2, 12], [8, 14], [0, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 11 true = [[2, 12], [0, 7, 8], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [0, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 12 false = [[2], [1, 11], [7, 14], [0, 7, 8], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [1, 11], [7, 14], [0, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 12 true = [[1, 11], [0, 7, 8], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [0, 7, 8], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 14 false = [[1, 11], [2, 12], [7, 12], [8, 11], [0, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[1, 11], [2, 12], [7, 12], [8, 11], [0, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] 14 true = [[1, 11], [2, 12], [0, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [2, 12], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2322) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2323) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2323)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2326) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2326) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2326) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2326) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2326) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2325) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2326) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2326)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2333) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2333) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2333) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2335) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2333) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2331) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2333) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2333)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2335) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2340) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1448)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2335) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1861) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2340) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1861)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2335) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2329)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2329) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2340) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2329)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2335) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2335) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2340) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2335)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2342 : FcLB (evalCNF [[7, 8], [7, 12], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_252

theorem s_K5_p_2343 : FcLB (evalCNF [[7, 8], [7, 12], [2, 12, 13], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2289 s_K5_p_2342

theorem s_K5_p_2344 : FcLB (evalCNF [[1, 11], [7, 8], [7, 12], [2, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2343

theorem s_K5_p_2345 : FcLB (evalCNF [[1, 11], [7, 12], [0, 7, 8], [2, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2344

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2346 : FcLB (evalCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 0 false = [[1, 11], [7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 0 true = [[1, 11], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 11], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 1 false = [[11], [0, 7, 8], [2, 12, 13], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[11], [0, 7, 8], [2, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 1 true = [[0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 2 false = [[1, 11], [12, 13], [0, 7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 11], [12, 13], [0, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 2 true = [[1, 11], [0, 7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 11], [0, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 7 false = [[0, 8], [1, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 7 true = [[1, 11], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 11], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 8 false = [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 11], [2, 12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 8 true = [[1, 11], [2, 12, 13], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [2, 12, 13], [7, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 11 false = [[1], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 11 true = [[0, 7, 8], [2, 12, 13], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 7, 8], [2, 12, 13], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 12 false = [[1, 11], [2, 13], [7, 14], [0, 7, 8], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 11], [2, 13], [7, 14], [0, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 12 true = [[1, 11], [0, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [0, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 13 false = [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 13 true = [[1, 11], [0, 7, 8], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [0, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 14 false = [[1, 11], [7, 12], [0, 7, 8], [2, 12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 11], [7, 12], [0, 7, 8], [2, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 11, 13, 14]] 14 true = [[1, 11], [0, 7, 8], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [0, 7, 8], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2274) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2277) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2277)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2300)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2345) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2300) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2300)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2297) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2299) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2299)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2345) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1365)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1867) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2345) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1867)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2345) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2302)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2345) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2320)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2345) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2341)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2347 : FcLB (evalCNF [[7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2266

theorem s_K5_p_2348 : FcLB (evalCNF [[1, 10], [7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2347

theorem s_K5_p_2349 : FcLB (evalCNF [[2, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2275

theorem s_K5_p_2350 : FcLB (evalCNF [[1, 10], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2349

theorem s_K5_p_2351 : FcLB (evalCNF [[7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1165

theorem s_K5_p_2352 : FcLB (evalCNF [[1, 10], [12, 13], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2353 : FcLB (evalCNF [[8], [1, 10], [12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2352

theorem s_K5_p_2354 : FcLB (evalCNF [[1], [12, 13], [8, 13, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1153

theorem s_K5_p_2355 : FcLB (evalCNF [[1, 10], [12, 13], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2354

theorem s_K5_p_2356 : FcLB (evalCNF [[1, 10], [12, 13], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2080

theorem s_K5_p_2357 : FcLB (evalCNF [[1, 10], [7, 8], [7, 10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2358 : FcLB (evalCNF [[13], [1, 10], [7, 8], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2357

theorem s_K5_p_2359 : FcLB (evalCNF [[1, 10], [7, 8], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2360 : FcLB (evalCNF [[1, 10], [7, 8], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2359

theorem s_K5_p_2361 : FcLB (evalCNF [[7, 8], [8, 13], [12, 13], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2362 : FcLB (evalCNF [[1, 10], [7, 8], [8, 13], [12, 13], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_919 s_K5_p_2361

theorem s_K5_p_2363 : FcLB (evalCNF [[1], [12, 13], [13, 14]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1009

theorem s_K5_p_2364 : FcLB (evalCNF [[1, 10], [12, 13], [13, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2363

theorem s_K5_p_2365 : FcLB (evalCNF [[7], [1, 10], [12, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2364

theorem s_K5_p_2366 : FcLB (evalCNF [[1], [7, 8], [8, 13, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1160

theorem s_K5_p_2367 : FcLB (evalCNF [[1, 10], [7, 8], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2366

theorem s_K5_p_2368 : FcLB (evalCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 1 false = [[10], [7, 8], [12, 13], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [7, 8], [12, 13], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 1 true = [[7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 7 false = [[8], [1, 10], [12, 13], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 10], [12, 13], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 7 true = [[1, 10], [12, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [12, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 8 false = [[7], [1, 10], [12, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 10], [12, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 8 true = [[1, 10], [12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 10 false = [[1], [7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 10 true = [[7, 8], [12, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [12, 13], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 12 false = [[13], [1, 10], [7, 8], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [1, 10], [7, 8], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 12 true = [[1, 10], [7, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 13 false = [[12], [1, 10], [7, 8], [8, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 10], [7, 8], [8, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 13 true = [[1, 10], [7, 8], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 14 false = [[1, 10], [7, 8], [8, 13], [12, 13], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [7, 8], [8, 13], [12, 13], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [7, 8], [12, 13], [8, 13, 14], [7, 10, 12, 14]] 14 true = [[1, 10], [7, 8], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [7, 8], [12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 7, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2351) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2351) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2351) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2351) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2351) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_755) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2351) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2351)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2355 rfl (le_of_ble rfl) s_K5_p_2353) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2356)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km5 hn hn1_12 hr1_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2355 rfl (le_of_ble rfl) s_K5_p_2353)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km5 hn hn0_13 hr1_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2355 rfl (le_of_ble rfl) s_K5_p_2353) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2353) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2356) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km5 hn hn1_12 hr0_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2365 rfl (le_of_ble rfl) s_K5_p_2356) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2356) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2356)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2365 rfl (le_of_ble rfl) s_K5_p_2356) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2360) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2356) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2356)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2356) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2356)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2278)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2278) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2278)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km5 hn hn0_13 hr1_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2367 rfl (le_of_ble rfl) s_K5_p_2358) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2360)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2358) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km4 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2362) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2360) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2360)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2369 : FcLB (evalCNF [[1, 10], [12, 13], [0, 7, 8], [8, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2368

theorem s_K5_p_2370 : FcLB (evalCNF [[1, 10], [7, 8], [8, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_741

theorem s_K5_p_2371 : FcLB (evalCNF [[1, 10], [0, 7, 8], [8, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2370

theorem s_K5_p_2372 : FcLB (evalCNF [[0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2347

theorem s_K5_p_2373 : FcLB (evalCNF [[2, 13], [7, 8], [7, 10, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_205

theorem s_K5_p_2374 : FcLB (evalCNF [[1, 10], [2, 13], [7, 8], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2373

theorem s_K5_p_2375 : FcLB (evalCNF [[1, 10], [2, 13], [7, 10, 14], [8, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2376 : FcLB (evalCNF [[2, 13], [0, 7, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1373

theorem s_K5_p_2377 : FcLB (evalCNF [[10], [2, 13], [0, 7, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2376

theorem s_K5_p_2378 : FcLB (evalCNF [[2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2373

theorem s_K5_p_2379 : FcLB (evalCNF [[2, 13], [7, 14], [0, 7, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2308

theorem s_K5_p_2380 : FcLB (evalCNF [[1], [2, 13], [7, 14], [0, 7, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2379

theorem s_K5_p_2381 : FcLB (evalCNF [[1, 10], [0, 7, 8], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1874

theorem s_K5_p_2382 : FcLB (evalCNF [[13], [1, 10], [0, 7, 8], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2381

theorem s_K5_p_2383 : FcLB (evalCNF [[1, 10], [7, 8], [7, 10, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_205

theorem s_K5_p_2384 : FcLB (evalCNF [[1, 10], [0, 7, 8], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2383

theorem s_K5_p_2385 : FcLB (evalCNF [[1, 10], [7, 8], [8, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_745

theorem s_K5_p_2386 : FcLB (evalCNF [[1, 10], [8, 14], [0, 7, 8], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2385

theorem s_K5_p_2387 : FcLB (evalCNF [[2], [1, 10], [8, 14], [0, 7, 8], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2386

theorem s_K5_p_2388 : FcLB (evalCNF [[2, 13], [7, 8], [8, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2389 : FcLB (evalCNF [[10], [2, 13], [7, 8], [8, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2388

theorem s_K5_p_2390 : FcLB (evalCNF [[2, 13], [7, 8], [7, 10], [8, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2391 : FcLB (evalCNF [[1, 10], [2, 13], [7, 8], [7, 10], [8, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2389 s_K5_p_2390

theorem s_K5_p_2392 : FcLB (evalCNF [[1, 10], [2, 13], [7, 10], [8, 13], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2391

theorem s_K5_p_2393 : FcLB (evalCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]]) 10 :=
  have hn : isNormCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 0 false = [[1, 10], [2, 13], [7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 0 true = [[1, 10], [2, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [2, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 1 false = [[10], [2, 13], [0, 7, 8], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [2, 13], [0, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 1 true = [[2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 2 false = [[13], [1, 10], [0, 7, 8], [7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[13], [1, 10], [0, 7, 8], [7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 2 true = [[1, 10], [0, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 10], [0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 7 false = [[0, 8], [1, 10], [2, 13], [10, 14], [8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 10], [2, 13], [10, 14], [8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 7 true = [[1, 10], [2, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [2, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 8 false = [[0, 7], [1, 10], [2, 13], [13, 14], [7, 10, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 10], [2, 13], [13, 14], [7, 10, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 8 true = [[1, 10], [2, 13], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [2, 13], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 10 false = [[1], [2, 13], [7, 14], [0, 7, 8], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [2, 13], [7, 14], [0, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 10 true = [[2, 13], [0, 7, 8], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [0, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 13 false = [[2], [1, 10], [8, 14], [0, 7, 8], [7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [1, 10], [8, 14], [0, 7, 8], [7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 13 true = [[1, 10], [0, 7, 8], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [0, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 14 false = [[1, 10], [2, 13], [7, 10], [8, 13], [0, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [2, 13], [7, 10], [8, 13], [0, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] 14 true = [[1, 10], [2, 13], [0, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [2, 13], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1907)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2375)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2374) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2375) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2375)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2378) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2378) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2378) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2378) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2378) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2377) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2378) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2378)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2384) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2384) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2384) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2387) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2384) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2384)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2382) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2384) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2384)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2387) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2392) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1393)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1907)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2387) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1907)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1907) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2392) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1907)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2387) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2380) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2392) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2380)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2387) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2387) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2392) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2387)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2394 : FcLB (evalCNF [[2, 12], [7, 8], [8, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_746

theorem s_K5_p_2395 : FcLB (evalCNF [[1, 10], [7, 8], [8, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_746

theorem s_K5_p_2396 : FcLB (evalCNF [[8], [1, 10], [2, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1366

theorem s_K5_p_2397 : FcLB (evalCNF [[1, 10], [2, 12], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2398 : FcLB (evalCNF [[1, 10], [2, 12], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2397

theorem s_K5_p_2399 : FcLB (evalCNF [[1], [2, 12], [7, 8], [8, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2327

theorem s_K5_p_2400 : FcLB (evalCNF [[2], [1, 10], [7, 8], [8, 14], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2385

theorem s_K5_p_2401 : FcLB (evalCNF [[8], [1, 10], [2, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2397

theorem s_K5_p_2402 : FcLB (evalCNF [[1], [2, 12], [8, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1397

theorem s_K5_p_2403 : FcLB (evalCNF [[1, 10], [2, 12], [8, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2402

theorem s_K5_p_2404 : FcLB (evalCNF [[1], [2, 12]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1932

theorem s_K5_p_2405 : FcLB (evalCNF [[1, 10], [2, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2404

theorem s_K5_p_2406 : FcLB (evalCNF [[14], [1, 10], [2, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2405

theorem s_K5_p_2407 : FcLB (evalCNF [[7], [14], [1, 10], [2, 12]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2406

theorem s_K5_p_2408 : FcLB (evalCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 1 false = [[10], [2, 12], [7, 8], [8, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [2, 12], [7, 8], [8, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 1 true = [[2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 2 false = [[12], [1, 10], [7, 8], [8, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [1, 10], [7, 8], [8, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 2 true = [[1, 10], [7, 8], [8, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 10], [7, 8], [8, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 7 false = [[8], [1, 10], [2, 12], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 10], [2, 12], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 7 true = [[1, 10], [2, 12], [8, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [2, 12], [8, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 8 false = [[7], [14], [1, 10], [2, 12]] := rfl
  have hn0_8 : isNormCNF [[7], [14], [1, 10], [2, 12]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 8 true = [[1, 10], [2, 12], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [2, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 10 false = [[1], [2, 12], [7, 8], [8, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [2, 12], [7, 8], [8, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 10 true = [[2, 12], [7, 8], [8, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [7, 8], [8, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 12 false = [[2], [1, 10], [7, 8], [8, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [1, 10], [7, 8], [8, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 12 true = [[1, 10], [7, 8], [8, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [7, 8], [8, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 14 false = [[8], [1, 10], [2, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[8], [1, 10], [2, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [2, 12], [7, 8], [8, 14], [7, 10, 12, 14]] 14 true = [[1, 10], [2, 12], [7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [2, 12], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 7, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2394)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2394)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2398) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2394)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2394)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2394)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2401) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2394) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2394)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2395)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2398) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2395)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2401) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2395) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2395)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2403 rfl (le_of_ble rfl) s_K5_p_2396) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2396) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2401) (fg_km5 hn hn1_14 hr1_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2403 rfl (le_of_ble rfl) s_K5_p_2396)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2398) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2398) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2401) (fg_km5 hn hn1_14 hr0_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2407 rfl (le_of_ble rfl) s_K5_p_2398) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2398) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2398)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2399) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2401) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2399)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2400) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2401) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2400)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2409 : FcLB (evalCNF [[1, 10], [2, 12], [8, 14], [0, 7, 8], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2408

theorem s_K5_p_2410 : FcLB (evalCNF [[7, 8], [8, 13], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_42

theorem s_K5_p_2411 : FcLB (evalCNF [[7, 8], [8, 13], [2, 12, 13], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2361 s_K5_p_2410

theorem s_K5_p_2412 : FcLB (evalCNF [[1, 10], [7, 8], [8, 13], [2, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2411

theorem s_K5_p_2413 : FcLB (evalCNF [[1, 10], [8, 13], [0, 7, 8], [2, 12, 13], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2412

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2414 : FcLB (evalCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 0 false = [[1, 10], [7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 0 true = [[1, 10], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 1 false = [[10], [0, 7, 8], [2, 12, 13], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 7, 8], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 1 true = [[0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 2 false = [[1, 10], [12, 13], [0, 7, 8], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 10], [12, 13], [0, 7, 8], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 2 true = [[1, 10], [0, 7, 8], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 10], [0, 7, 8], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 7 false = [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 7 true = [[1, 10], [2, 12, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 8 false = [[0, 7], [1, 10], [13, 14], [2, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 10], [13, 14], [2, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 8 true = [[1, 10], [2, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [2, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 10 false = [[1], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 7, 8], [2, 12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 10 true = [[0, 7, 8], [2, 12, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 7, 8], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 12 false = [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 12 true = [[1, 10], [0, 7, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [0, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 13 false = [[1, 10], [2, 12], [8, 14], [0, 7, 8], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 10], [2, 12], [8, 14], [0, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 13 true = [[1, 10], [0, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [0, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 14 false = [[1, 10], [8, 13], [0, 7, 8], [2, 12, 13], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [8, 13], [0, 7, 8], [2, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [0, 7, 8], [2, 12, 13], [8, 13, 14], [7, 10, 12, 14]] 14 true = [[1, 10], [0, 7, 8], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [0, 7, 8], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2348) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2350) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2350)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_2372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2372)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2413) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2372) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2372)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2371)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2369) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2371) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2371)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2413) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1410)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1890) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2413) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1890)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2302)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2302) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2413) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2302)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2413) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2393)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2413) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2409)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2415 : FcLB (evalCNF [[7, 8], [12, 13], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2264

theorem s_K5_p_2416 : FcLB (evalCNF [[12, 13], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1336

theorem s_K5_p_2417 : FcLB (evalCNF [[12, 13], [0, 7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2415 s_K5_p_2416

theorem s_K5_p_2418 : FcLB (evalCNF [[8], [10, 11], [10, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1013

theorem s_K5_p_2419 : FcLB (evalCNF [[8, 11], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_2420 : FcLB (evalCNF [[10, 11], [8, 11, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2419

theorem s_K5_p_2421 : FcLB (evalCNF [[7], [10, 11], [11, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1017

theorem s_K5_p_2422 : FcLB (evalCNF [[7, 10], [10, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_2423 : FcLB (evalCNF [[10, 11], [7, 10, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2422

theorem s_K5_p_2424 : FcLB (evalCNF [[11], [7, 8], [7, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1157

theorem s_K5_p_2425 : FcLB (evalCNF [[7, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_2426 : FcLB (evalCNF [[7, 8], [8, 11, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2425

theorem s_K5_p_2427 : FcLB (evalCNF [[10], [7, 8], [8, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1161

theorem s_K5_p_2428 : FcLB (evalCNF [[7, 8], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_2429 : FcLB (evalCNF [[7, 8], [7, 10, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2428

theorem s_K5_p_2430 : FcLB (evalCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]]) 6 :=
  have hn : isNormCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 7 false = [[8], [10, 11], [10, 14]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 7 true = [[10, 11], [8, 11, 14]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 8 false = [[7], [10, 11], [11, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [10, 11], [11, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 8 true = [[10, 11], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[10, 11], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 10 false = [[11], [7, 8], [7, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 8], [7, 14]] = true := rfl
  have hr1_10 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 10 true = [[7, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[7, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 11 false = [[10], [7, 8], [8, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [7, 8], [8, 14]] = true := rfl
  have hr1_11 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 11 true = [[7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[7, 8], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 14 false = [[7, 8], [7, 10], [8, 11], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 8], [7, 10], [8, 11], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] 14 true = [[7, 8], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [10, 11]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2420) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2420) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2420) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2420)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2420) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2420)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2423) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2423) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2423)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2423) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2423)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2426) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2426)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2426) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2426)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2429) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2429)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_2431 : FcLB (evalCNF [[7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2430 s_K5_p_27

theorem s_K5_p_2432 : FcLB (evalCNF [[7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2431

theorem s_K5_p_2433 : FcLB (evalCNF [[7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2432

theorem s_K5_p_2434 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2433

theorem s_K5_p_2435 : FcLB (evalCNF [[7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2430

theorem s_K5_p_2436 : FcLB (evalCNF [[2], [7, 8], [10, 11], [7, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2430

theorem s_K5_p_2437 : FcLB (evalCNF [[2, 13], [10, 11], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2438 : FcLB (evalCNF [[7], [2, 13], [10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2437

theorem s_K5_p_2439 : FcLB (evalCNF [[2], [10, 11], [10, 14]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1013

theorem s_K5_p_2440 : FcLB (evalCNF [[2, 13], [10, 11], [10, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2439

theorem s_K5_p_2441 : FcLB (evalCNF [[8], [2, 13], [10, 11], [10, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2440

theorem s_K5_p_2442 : FcLB (evalCNF [[2, 13], [10, 11], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1696

theorem s_K5_p_2443 : FcLB (evalCNF [[2, 13], [7, 8], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2444 : FcLB (evalCNF [[2, 13], [7, 8], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2443

theorem s_K5_p_2445 : FcLB (evalCNF [[2, 13], [7, 8], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2446 : FcLB (evalCNF [[10], [2, 13], [7, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2445

theorem s_K5_p_2447 : FcLB (evalCNF [[7, 8], [7, 10], [10, 11], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2448 : FcLB (evalCNF [[2, 13], [7, 8], [7, 10], [10, 11], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_922 s_K5_p_2447

theorem s_K5_p_2449 : FcLB (evalCNF [[2], [10, 11], [7, 10, 14]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2423

theorem s_K5_p_2450 : FcLB (evalCNF [[2, 13], [10, 11], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2449

theorem s_K5_p_2451 : FcLB (evalCNF [[2], [7, 8], [7, 14]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1157

theorem s_K5_p_2452 : FcLB (evalCNF [[2, 13], [7, 8], [7, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2451

theorem s_K5_p_2453 : FcLB (evalCNF [[11], [2, 13], [7, 8], [7, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2452

theorem s_K5_p_2454 : FcLB (evalCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 2 false = [[13], [7, 8], [10, 11], [7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[13], [7, 8], [10, 11], [7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 2 true = [[7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 7 false = [[8], [2, 13], [10, 11], [10, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [2, 13], [10, 11], [10, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 7 true = [[2, 13], [10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 13], [10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 8 false = [[7], [2, 13], [10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [2, 13], [10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 8 true = [[2, 13], [10, 11], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [10, 11], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 10 false = [[11], [2, 13], [7, 8], [7, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [2, 13], [7, 8], [7, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 10 true = [[2, 13], [7, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 11 false = [[10], [2, 13], [7, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [2, 13], [7, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 11 true = [[2, 13], [7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [7, 8], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 13 false = [[2], [7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 13 true = [[7, 8], [10, 11], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [10, 11], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 14 false = [[2, 13], [7, 8], [7, 10], [10, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[2, 13], [7, 8], [7, 10], [10, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [7, 8], [10, 11], [7, 10, 14], [8, 11, 13, 14]] 14 true = [[2, 13], [7, 8], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [7, 8], [10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 7, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2435) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2435) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2435) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2435) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2435) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_64) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2435) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2435)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km5 hn hn1_8 hr0_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2441 rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2442)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2441 rfl (le_of_ble rfl) s_K5_p_2442) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2444) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km5 hn hn1_11 hr0_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2441 rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km4 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2442) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2442)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km5 hn hn0_10 hr1_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2450 rfl (le_of_ble rfl) s_K5_p_2438) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2444)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km5 hn hn1_11 hr1_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2450 rfl (le_of_ble rfl) s_K5_p_2438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2438) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2453 rfl (le_of_ble rfl) s_K5_p_2444) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2444) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2444)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2444) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2444)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km4 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2444) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2444)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2446) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2448) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2436)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2455 : FcLB (evalCNF [[2, 13], [7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2454

theorem s_K5_p_2456 : FcLB (evalCNF [[2, 13], [10, 11], [7, 10, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_182

theorem s_K5_p_2457 : FcLB (evalCNF [[2, 13], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2456

theorem s_K5_p_2458 : FcLB (evalCNF [[2, 13], [10, 11], [0, 7, 8], [7, 10, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2454

theorem s_K5_p_2459 : FcLB (evalCNF [[2, 13], [7, 8], [7, 10, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_28

theorem s_K5_p_2460 : FcLB (evalCNF [[2, 13], [0, 7, 8], [7, 10, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2459

theorem s_K5_p_2461 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2432

theorem s_K5_p_2462 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2431

theorem s_K5_p_2463 : FcLB (evalCNF [[2], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2462

theorem s_K5_p_2464 : FcLB (evalCNF [[2, 13], [7, 8], [7, 10], [1, 10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2448

theorem s_K5_p_2465 : FcLB (evalCNF [[2, 13], [7, 10], [0, 7, 8], [1, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2464

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2466 : FcLB (evalCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 0 false = [[2, 13], [7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 0 true = [[2, 13], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 13], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 1 false = [[2, 13], [10, 11], [0, 7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[2, 13], [10, 11], [0, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 1 true = [[2, 13], [0, 7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 13], [0, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 2 false = [[13], [0, 7, 8], [1, 10, 11], [7, 10, 14]] := rfl
  have hn0_2 : isNormCNF [[13], [0, 7, 8], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 2 true = [[0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 7 false = [[0, 8], [2, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [2, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 7 true = [[2, 13], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 13], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 8 false = [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [2, 13], [1, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 8 true = [[2, 13], [1, 10, 11], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 10 false = [[1, 11], [2, 13], [7, 14], [0, 7, 8], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [2, 13], [7, 14], [0, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 10 true = [[2, 13], [0, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [0, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 11 false = [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [2, 13], [0, 7, 8], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 11 true = [[2, 13], [0, 7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [0, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 13 false = [[2], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 13 true = [[0, 7, 8], [1, 10, 11], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 7, 8], [1, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 14 false = [[2, 13], [7, 10], [0, 7, 8], [1, 10, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[2, 13], [7, 10], [0, 7, 8], [1, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 13, 14]] 14 true = [[2, 13], [0, 7, 8], [1, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [0, 7, 8], [1, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2457)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2455) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2457) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2457)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2458) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2460) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2460)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2465) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2461) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2461)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2465) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1430)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1919)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1919) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2465) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1919)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2320)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2320) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2465) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2320)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2393) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2465) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2393)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2465) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2463)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2467 : FcLB (evalCNF [[7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2430

theorem s_K5_p_2468 : FcLB (evalCNF [[2, 12], [10, 11], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2469 : FcLB (evalCNF [[8], [2, 12], [10, 11], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2468

theorem s_K5_p_2470 : FcLB (evalCNF [[2], [10, 11], [8, 11, 14]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2420

theorem s_K5_p_2471 : FcLB (evalCNF [[2, 12], [10, 11], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2470

theorem s_K5_p_2472 : FcLB (evalCNF [[2, 12], [10, 11], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2204

theorem s_K5_p_2473 : FcLB (evalCNF [[2, 12], [7, 8], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2474 : FcLB (evalCNF [[11], [2, 12], [7, 8], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2473

theorem s_K5_p_2475 : FcLB (evalCNF [[2, 12], [7, 8], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2476 : FcLB (evalCNF [[2, 12], [7, 8], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2475

theorem s_K5_p_2477 : FcLB (evalCNF [[7, 8], [8, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2478 : FcLB (evalCNF [[12], [7, 8], [8, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2477

theorem s_K5_p_2479 : FcLB (evalCNF [[7, 8], [8, 11], [10, 11], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_2480 : FcLB (evalCNF [[2, 12], [7, 8], [8, 11], [10, 11], [7, 10, 12]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_2478 s_K5_p_2479

theorem s_K5_p_2481 : FcLB (evalCNF [[2], [10, 11], [11, 14]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1017

theorem s_K5_p_2482 : FcLB (evalCNF [[2, 12], [10, 11], [11, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2481

theorem s_K5_p_2483 : FcLB (evalCNF [[7], [2, 12], [10, 11], [11, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2482

theorem s_K5_p_2484 : FcLB (evalCNF [[2], [7, 8], [8, 11, 14]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2426

theorem s_K5_p_2485 : FcLB (evalCNF [[2, 12], [7, 8], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2484

theorem s_K5_p_2486 : FcLB (evalCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]]) 9 :=
  have hn : isNormCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 2 false = [[12], [7, 8], [10, 11], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [7, 8], [10, 11], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 2 true = [[7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 7 false = [[8], [2, 12], [10, 11], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [2, 12], [10, 11], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 7 true = [[2, 12], [10, 11], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 12], [10, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 8 false = [[7], [2, 12], [10, 11], [11, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [2, 12], [10, 11], [11, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 8 true = [[2, 12], [10, 11], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 12], [10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 10 false = [[11], [2, 12], [7, 8], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [2, 12], [7, 8], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 10 true = [[2, 12], [7, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [7, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 11 false = [[10], [2, 12], [7, 8], [8, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [2, 12], [7, 8], [8, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 11 true = [[2, 12], [7, 8], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 12 false = [[2], [7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 12 true = [[7, 8], [10, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [10, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 14 false = [[2, 12], [7, 8], [8, 11], [10, 11], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[2, 12], [7, 8], [8, 11], [10, 11], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [7, 8], [10, 11], [8, 11, 14], [7, 10, 12, 14]] 14 true = [[2, 12], [7, 8], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [7, 8], [10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 7, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2467) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2467) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2467) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2467) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2467) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_836) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2467) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2467)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km5 hn hn0_8 hr1_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2471 rfl (le_of_ble rfl) s_K5_p_2469) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km5 hn hn1_10 hr1_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2471 rfl (le_of_ble rfl) s_K5_p_2469)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km5 hn hn0_11 hr1_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2471 rfl (le_of_ble rfl) s_K5_p_2469) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2469) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km5 hn hn1_10 hr0_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2483 rfl (le_of_ble rfl) s_K5_p_2472) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2472) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2483 rfl (le_of_ble rfl) s_K5_p_2472) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2476) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2472) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2472) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km4 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2472) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2472)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km5 hn hn0_11 hr1_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2485 rfl (le_of_ble rfl) s_K5_p_2474) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2474) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2476) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2476) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2476)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2436) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2480) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2436)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2487 : FcLB (evalCNF [[2, 12], [7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2486

theorem s_K5_p_2488 : FcLB (evalCNF [[2, 12], [10, 11], [8, 11, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_872

theorem s_K5_p_2489 : FcLB (evalCNF [[2, 12], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2488

theorem s_K5_p_2490 : FcLB (evalCNF [[2, 12], [10, 11], [0, 7, 8], [8, 11, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2486

theorem s_K5_p_2491 : FcLB (evalCNF [[2, 12], [7, 8], [8, 11, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_831

theorem s_K5_p_2492 : FcLB (evalCNF [[2, 12], [0, 7, 8], [8, 11, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2491

theorem s_K5_p_2493 : FcLB (evalCNF [[7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2431

theorem s_K5_p_2494 : FcLB (evalCNF [[0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2493

theorem s_K5_p_2495 : FcLB (evalCNF [[2, 12], [7, 8], [8, 11], [1, 10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2480

theorem s_K5_p_2496 : FcLB (evalCNF [[2, 12], [8, 11], [0, 7, 8], [1, 10, 11], [7, 10, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2495

set_option maxHeartbeats 4000000 in
theorem s_K5_p_2497 : FcLB (evalCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 0 false = [[2, 12], [7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 0 true = [[2, 12], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 1 false = [[2, 12], [10, 11], [0, 7, 8], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[2, 12], [10, 11], [0, 7, 8], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 1 true = [[2, 12], [0, 7, 8], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 12], [0, 7, 8], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 2 false = [[12], [0, 7, 8], [1, 10, 11], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 7, 8], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 2 true = [[0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 7 false = [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 7 true = [[2, 12], [1, 10, 11], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 12], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 8 false = [[0, 7], [2, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [2, 12], [11, 14], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 8 true = [[2, 12], [1, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 12], [1, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 10 false = [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 10 true = [[2, 12], [0, 7, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [0, 7, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 11 false = [[1, 10], [2, 12], [8, 14], [0, 7, 8], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [2, 12], [8, 14], [0, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 11 true = [[2, 12], [0, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [0, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 12 false = [[2], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [0, 7, 8], [1, 10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 12 true = [[0, 7, 8], [1, 10, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 7, 8], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 14 false = [[2, 12], [8, 11], [0, 7, 8], [1, 10, 11], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[2, 12], [8, 11], [0, 7, 8], [1, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [0, 7, 8], [1, 10, 11], [8, 11, 14], [7, 10, 12, 14]] 14 true = [[2, 12], [0, 7, 8], [1, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [0, 7, 8], [1, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 7, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2487) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2489) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2489)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_2492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2490) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2492) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2492)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_2494)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2496) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2494) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2494)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2496) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1460)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1938)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1938) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2496) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1938)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2341)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2341) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2496) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2341)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2409) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2496) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2409)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2463) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2496) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2463)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_2498 : FcLB (evalCNF [[7, 8], [10, 11], [2, 12, 13], [7, 10, 12], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_924

theorem s_K5_p_2499 : FcLB (evalCNF [[7, 8], [1, 10, 11], [2, 12, 13], [7, 10, 12], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2498

end FcKernel.Certs
