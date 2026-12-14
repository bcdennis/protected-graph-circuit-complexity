import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c9
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c11
import FcKernel.Certs.K5_p_c19
import FcKernel.Certs.K5_p_c20
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c27
import FcKernel.Certs.K5_p_c29
import FcKernel.Certs.K5_p_c30
import FcKernel.Certs.K5_p_c31

namespace FcKernel.Certs

theorem s_K5_p_8000 : FcLB (evalCNF [[4, 11], [0, 5, 7], [2, 9, 12], [3, 7, 10, 12], [1, 5, 9, 10, 11]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7999

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8001 : FcLB (evalCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]]) 16 :=
  have hn : isNormCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 0 false = [[5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 0 true = [[4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 1 false = [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [5, 9, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 1 true = [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 2 false = [[0, 5, 7], [4, 11, 13], [9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 7], [4, 11, 13], [9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 2 true = [[0, 5, 7], [4, 11, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [4, 11, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 3 false = [[0, 5, 7], [4, 11, 13], [7, 10, 12], [2, 9, 12, 13], [1, 5, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 7], [4, 11, 13], [7, 10, 12], [2, 9, 12, 13], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 3 true = [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [1, 5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 4 false = [[11, 13], [0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[11, 13], [0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 4 true = [[0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 5 false = [[0, 7], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13], [3, 7, 10, 12]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [4, 11, 13], [1, 9, 10, 11], [2, 9, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 5 true = [[4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12]] := rfl
  have hn1_5 : isNormCNF [[4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 7 false = [[0, 5], [3, 10, 12], [4, 11, 13], [2, 9, 12, 13], [1, 5, 9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [3, 10, 12], [4, 11, 13], [2, 9, 12, 13], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 7 true = [[4, 11, 13], [2, 9, 12, 13], [1, 5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[4, 11, 13], [2, 9, 12, 13], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 9 false = [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[0, 5, 7], [2, 12, 13], [4, 11, 13], [1, 5, 10, 11], [3, 7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 9 true = [[0, 5, 7], [4, 11, 13], [3, 7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [4, 11, 13], [3, 7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 10 false = [[0, 5, 7], [3, 7, 12], [4, 11, 13], [1, 5, 9, 11], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[0, 5, 7], [3, 7, 12], [4, 11, 13], [1, 5, 9, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 10 true = [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 11 false = [[4, 13], [0, 5, 7], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[4, 13], [0, 5, 7], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 11 true = [[0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 12 false = [[0, 5, 7], [2, 9, 13], [3, 7, 10], [4, 11, 13], [1, 5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 5, 7], [2, 9, 13], [3, 7, 10], [4, 11, 13], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 12 true = [[0, 5, 7], [4, 11, 13], [1, 5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [4, 11, 13], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 13 false = [[4, 11], [0, 5, 7], [2, 9, 12], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[4, 11], [0, 5, 7], [2, 9, 12], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] 13 true = [[0, 5, 7], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7985) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7986) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7986)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7987)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7987)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7987)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7987)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7987) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7987)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7989)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7989) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7989) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7992) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7992)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7998)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7996) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7998) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2897)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2897) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2897)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7310)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7310) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7310)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7543)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7719)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7719) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7719)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7855)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7855) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7855)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7935) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8000) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7935)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8002 : FcLB (evalCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]]) 18 :=
  have hn : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 0 false = [[5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 0 true = [[2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 1 false = [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 1 true = [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 2 false = [[0, 5, 7], [9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 5, 7], [9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 2 true = [[0, 5, 7], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 3 false = [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14], [1, 5, 9, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [7, 10, 12, 14], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 3 true = [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 4 false = [[0, 5, 7], [11, 13, 14], [2, 9, 12, 13], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 7], [11, 13, 14], [2, 9, 12, 13], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 4 true = [[0, 5, 7], [2, 9, 12, 13], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 5 false = [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7], [1, 9, 10, 11], [2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 5 true = [[2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12, 13], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 7 false = [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 5], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 7 true = [[2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 9 false = [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 5, 7], [2, 12, 13], [1, 5, 10, 11], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 9 true = [[0, 5, 7], [4, 11, 13, 14], [3, 7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7], [4, 11, 13, 14], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 10 false = [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5, 7], [1, 5, 9, 11], [2, 9, 12, 13], [3, 7, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 10 true = [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 11 false = [[0, 5, 7], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 7], [4, 13, 14], [1, 5, 9, 10], [2, 9, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 11 true = [[0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 12 false = [[0, 5, 7], [2, 9, 13], [3, 7, 10, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[0, 5, 7], [2, 9, 13], [3, 7, 10, 14], [4, 11, 13, 14], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 12 true = [[0, 5, 7], [4, 11, 13, 14], [1, 5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7], [4, 11, 13, 14], [1, 5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 13 false = [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 5, 7], [2, 9, 12], [4, 11, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 13 true = [[0, 5, 7], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 14 false = [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 5, 7], [4, 11, 13], [2, 9, 12, 13], [3, 7, 10, 12], [1, 5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7], [2, 9, 12, 13], [4, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]] 14 true = [[0, 5, 7], [2, 9, 12, 13], [1, 5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7], [2, 9, 12, 13], [1, 5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km4 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7330) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7331) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7331)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_7334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km3 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7334)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7334) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7334)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_7335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km3 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7335)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7335) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7335)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_7337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7337)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7337) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_7337) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_7340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_7340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_7340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7340) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_7340) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2254)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2254) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2254)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6639)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6639) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6639)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7544) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7544)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7720) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7720)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7856)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7856) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7856)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7936) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7936)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7981) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8001) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7981)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8003 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6088

theorem s_K5_p_8004 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8003

theorem s_K5_p_8005 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8004

theorem s_K5_p_8006 : FcLB (evalCNF [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8004

theorem s_K5_p_8007 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6087

theorem s_K5_p_8008 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8007

theorem s_K5_p_8009 : FcLB (evalCNF [[12, 13], [5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8008

theorem s_K5_p_8010 : FcLB (evalCNF [[12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8009

theorem s_K5_p_8011 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]]) 8 :=
  have hn : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 5 false = [[7, 8], [10, 11], [7, 10, 14], [8, 11, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 5 true = [[7, 10, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[7, 10, 14], [8, 11, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 7 false = [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 7 true = [[5, 10, 11], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 8 false = [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 8 true = [[5, 10, 11], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 10 false = [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 10 true = [[5, 7, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 11 false = [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 11 true = [[5, 7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 14 false = [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 14]] 14 true = [[5, 7, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6063) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2430) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6079) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2430)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6063) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6028) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6079) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6028)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6042)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6063) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6042)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6042) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6079) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6042)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6063) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6053) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6079) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6053)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6063) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6063) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6079) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6063)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8012 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8011

theorem s_K5_p_8013 : FcLB (evalCNF [[4, 8, 11], [5, 7, 8], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6116

theorem s_K5_p_8014 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [4, 8, 11, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8013

theorem s_K5_p_8015 : FcLB (evalCNF [[5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6053 s_K5_p_393

theorem s_K5_p_8016 : FcLB (evalCNF [[5, 11], [3, 7, 14], [5, 7, 8], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8015

theorem s_K5_p_8017 : FcLB (evalCNF [[7, 10], [4, 8, 11], [5, 7, 8], [5, 10, 11]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6079 s_K5_p_6081

theorem s_K5_p_8018 : FcLB (evalCNF [[3, 7, 10], [4, 8, 11], [5, 7, 8], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8017

theorem s_K5_p_8019 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [8, 11, 14], [3, 7, 10, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8011

theorem s_K5_p_8020 : FcLB (evalCNF [[3, 7, 10], [5, 7, 8], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6081

theorem s_K5_p_8021 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8020

theorem s_K5_p_8022 : FcLB (evalCNF [[5, 10], [4, 8, 14], [5, 7, 8], [7, 10, 14]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6063 s_K5_p_792

theorem s_K5_p_8023 : FcLB (evalCNF [[5, 10], [4, 8, 14], [5, 7, 8], [3, 7, 10, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8022

theorem s_K5_p_8024 : FcLB (evalCNF [[7, 8], [10, 11], [7, 10, 14], [4, 8, 11, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2430

theorem s_K5_p_8025 : FcLB (evalCNF [[7, 8], [10, 11], [3, 7, 10, 14], [4, 8, 11, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8024

theorem s_K5_p_8026 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]]) 11 :=
  have hn : isNormCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] = true := rfl
  have hr0_3 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 3 false = [[5, 7, 8], [5, 10, 11], [7, 10, 14], [4, 8, 11, 14]] := rfl
  have hr1_3 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 3 true = [[5, 7, 8], [5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_3 : isNormCNF [[5, 7, 8], [5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_4 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 4 false = [[5, 7, 8], [5, 10, 11], [8, 11, 14], [3, 7, 10, 14]] := rfl
  have hn0_4 : isNormCNF [[5, 7, 8], [5, 10, 11], [8, 11, 14], [3, 7, 10, 14]] = true := rfl
  have hr1_4 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 4 true = [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14]] := rfl
  have hn1_4 : isNormCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 5 false = [[7, 8], [10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] := rfl
  have hn0_5 : isNormCNF [[7, 8], [10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 5 true = [[3, 7, 10, 14], [4, 8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 7, 10, 14], [4, 8, 11, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 7 false = [[5, 8], [3, 10, 14], [5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [3, 10, 14], [5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 7 true = [[5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 8 false = [[5, 7], [4, 11, 14], [5, 10, 11], [3, 7, 10, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [4, 11, 14], [5, 10, 11], [3, 7, 10, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 8 true = [[5, 10, 11], [3, 7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10, 11], [3, 7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 10 false = [[5, 11], [3, 7, 14], [5, 7, 8], [4, 8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [3, 7, 14], [5, 7, 8], [4, 8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 10 true = [[5, 7, 8], [4, 8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7, 8], [4, 8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 11 false = [[5, 10], [4, 8, 14], [5, 7, 8], [3, 7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [4, 8, 14], [5, 7, 8], [3, 7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 11 true = [[5, 7, 8], [3, 7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [3, 7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 14 false = [[3, 7, 10], [4, 8, 11], [5, 7, 8], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[3, 7, 10], [4, 8, 11], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7, 8], [5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]] 14 true = [[5, 7, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [3, 4, 5, 7, 8, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8014)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8014)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8014)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8014)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8012) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8014) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8021) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8021) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8021) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8021) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8021) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8019) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8021) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km4 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8023) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8025) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8023) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6659) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6659)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_7350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8023) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7350) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7350)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8023) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8016) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8016)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8023) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8023) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8018) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8023)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8027 : FcLB (evalCNF [[5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8026

theorem s_K5_p_8028 : FcLB (evalCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8027

theorem s_K5_p_8029 : FcLB (evalCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8028

theorem s_K5_p_8030 : FcLB (evalCNF [[0, 5, 7, 8], [1, 5, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8029

theorem s_K5_p_8031 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8003

theorem s_K5_p_8032 : FcLB (evalCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8031

theorem s_K5_p_8033 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6088

theorem s_K5_p_8034 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [1, 5, 10, 11], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8033

theorem s_K5_p_8035 : FcLB (evalCNF [[2, 12, 13], [0, 5, 7, 8], [1, 5, 10, 11], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 16 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8034

theorem s_K5_p_8036 : FcLB (evalCNF [[5, 11], [12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_400

theorem s_K5_p_8037 : FcLB (evalCNF [[5, 11], [12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8036

theorem s_K5_p_8038 : FcLB (evalCNF [[5, 11], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8037

theorem s_K5_p_8039 : FcLB (evalCNF [[1, 5, 11], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8038

theorem s_K5_p_8040 : FcLB (evalCNF [[5, 11], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8038

theorem s_K5_p_8041 : FcLB (evalCNF [[2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2519

theorem s_K5_p_8042 : FcLB (evalCNF [[12, 13], [1, 5, 11], [5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8037

theorem s_K5_p_8043 : FcLB (evalCNF [[12, 13], [1, 5, 11], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8042

theorem s_K5_p_8044 : FcLB (evalCNF [[1, 5, 11], [3, 7, 14], [5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8016

theorem s_K5_p_8045 : FcLB (evalCNF [[1, 5, 11], [3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8044

theorem s_K5_p_8046 : FcLB (evalCNF [[1, 5, 11], [3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8045

theorem s_K5_p_8047 : FcLB (evalCNF [[1, 5, 11], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8046

theorem s_K5_p_8048 : FcLB (evalCNF [[5, 11], [2, 12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8036

theorem s_K5_p_8049 : FcLB (evalCNF [[1, 5, 11], [2, 12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8048

theorem s_K5_p_8050 : FcLB (evalCNF [[1, 5, 11], [2, 12, 13], [7, 12, 14], [0, 5, 7, 8], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8049

theorem s_K5_p_8051 : FcLB (evalCNF [[5, 11], [12, 13], [5, 7, 8], [3, 7, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_400

theorem s_K5_p_8052 : FcLB (evalCNF [[5, 11], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8051

theorem s_K5_p_8053 : FcLB (evalCNF [[1, 5, 11], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8052

theorem s_K5_p_8054 : FcLB (evalCNF [[1, 5, 11], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8053

theorem s_K5_p_8055 : FcLB (evalCNF [[2, 12, 13], [3, 12, 14], [4, 8, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6226

theorem s_K5_p_8056 : FcLB (evalCNF [[2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8055

theorem s_K5_p_8057 : FcLB (evalCNF [[5], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8056

theorem s_K5_p_8058 : FcLB (evalCNF [[12, 13], [5, 7, 8], [7, 12, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1165 s_K5_p_388

theorem s_K5_p_8059 : FcLB (evalCNF [[12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8058

theorem s_K5_p_8060 : FcLB (evalCNF [[12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8059

theorem s_K5_p_8061 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8060

theorem s_K5_p_8062 : FcLB (evalCNF [[1], [7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2517

theorem s_K5_p_8063 : FcLB (evalCNF [[1, 5], [12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8060

theorem s_K5_p_8064 : FcLB (evalCNF [[7, 14], [8, 14], [5, 7, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_25

theorem s_K5_p_8065 : FcLB (evalCNF [[7, 14], [4, 8, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8064

theorem s_K5_p_8066 : FcLB (evalCNF [[3, 7, 14], [4, 8, 14], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8065

theorem s_K5_p_8067 : FcLB (evalCNF [[1, 5], [3, 7, 14], [4, 8, 14], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8066

theorem s_K5_p_8068 : FcLB (evalCNF [[1, 5], [3, 7, 14], [5, 7, 8], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8067

theorem s_K5_p_8069 : FcLB (evalCNF [[1, 5], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8068

theorem s_K5_p_8070 : FcLB (evalCNF [[2, 13], [3, 7, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6675

theorem s_K5_p_8071 : FcLB (evalCNF [[5], [2, 13], [3, 7, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8070

theorem s_K5_p_8072 : FcLB (evalCNF [[7, 14], [5, 7, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_8073 : FcLB (evalCNF [[3, 7, 14], [5, 7, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8072

theorem s_K5_p_8074 : FcLB (evalCNF [[2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8073

theorem s_K5_p_8075 : FcLB (evalCNF [[7, 8], [3, 7, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_33

theorem s_K5_p_8076 : FcLB (evalCNF [[2, 13], [7, 8], [3, 7, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8075

theorem s_K5_p_8077 : FcLB (evalCNF [[1], [2, 13], [7, 8], [3, 7, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8076

theorem s_K5_p_8078 : FcLB (evalCNF [[1, 5], [3, 7], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8079 : FcLB (evalCNF [[1, 5], [3, 7, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8078

theorem s_K5_p_8080 : FcLB (evalCNF [[13], [1, 5], [3, 7, 14], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8079

theorem s_K5_p_8081 : FcLB (evalCNF [[1, 5], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8073

theorem s_K5_p_8082 : FcLB (evalCNF [[8, 14], [3, 7, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8064

theorem s_K5_p_8083 : FcLB (evalCNF [[1, 5], [8, 14], [3, 7, 14], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8082

theorem s_K5_p_8084 : FcLB (evalCNF [[2], [1, 5], [8, 14], [3, 7, 14], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8083

theorem s_K5_p_8085 : FcLB (evalCNF [[2, 13], [7, 14], [5, 7, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8072

theorem s_K5_p_8086 : FcLB (evalCNF [[1, 5], [2, 13], [7, 14], [5, 7, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8085

theorem s_K5_p_8087 : FcLB (evalCNF [[1, 5], [2, 13], [5, 7, 8], [8, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8088 : FcLB (evalCNF [[3, 14], [5, 8], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8089 : FcLB (evalCNF [[2, 13], [5, 8], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8090 : FcLB (evalCNF [[3, 14], [5, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6260

theorem s_K5_p_8091 : FcLB (evalCNF [[13], [3, 14], [5, 8]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8090

theorem s_K5_p_8092 : FcLB (evalCNF [[2, 13], [5, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6263

theorem s_K5_p_8093 : FcLB (evalCNF [[14], [2, 13], [5, 8]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8092

theorem s_K5_p_8094 : FcLB (evalCNF [[13], [14], [5, 8]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_320

theorem s_K5_p_8095 : FcLB (evalCNF [[2, 13], [3, 14], [5, 8], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8088 s_K5_p_8089 s_K5_p_8091 s_K5_p_8093 s_K5_p_8094

theorem s_K5_p_8096 : FcLB (evalCNF [[1, 5], [2, 13], [3, 14], [5, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8095

theorem s_K5_p_8097 : FcLB (evalCNF [[3, 7], [8, 13], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8098 : FcLB (evalCNF [[1, 5], [8, 13], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8099 : FcLB (evalCNF [[3, 7], [8, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1514

theorem s_K5_p_8100 : FcLB (evalCNF [[5], [3, 7], [8, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8099

theorem s_K5_p_8101 : FcLB (evalCNF [[1, 5], [8, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1517

theorem s_K5_p_8102 : FcLB (evalCNF [[7], [1, 5], [8, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8101

theorem s_K5_p_8103 : FcLB (evalCNF [[5], [7], [8, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1224

theorem s_K5_p_8104 : FcLB (evalCNF [[1, 5], [3, 7], [8, 13], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8097 s_K5_p_8098 s_K5_p_8100 s_K5_p_8102 s_K5_p_8103

theorem s_K5_p_8105 : FcLB (evalCNF [[1, 5], [2, 13], [3, 7], [8, 13], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8104

theorem s_K5_p_8106 : FcLB (evalCNF [[2, 13], [7, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8107 : FcLB (evalCNF [[5], [2, 13], [7, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8106

theorem s_K5_p_8108 : FcLB (evalCNF [[2, 13], [5, 7], [7, 14], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8109 : FcLB (evalCNF [[1, 5], [2, 13], [5, 7], [7, 14], [13, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8107 s_K5_p_8108

theorem s_K5_p_8110 : FcLB (evalCNF [[1, 5], [2, 13], [5, 7], [13, 14], [3, 7, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8109

theorem s_K5_p_8111 : FcLB (evalCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]]) 10 :=
  have hn : isNormCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 1 false = [[5], [2, 13], [3, 7, 14], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [2, 13], [3, 7, 14], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 1 true = [[2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 2 false = [[13], [1, 5], [3, 7, 14], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[13], [1, 5], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 2 true = [[1, 5], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 3 false = [[1, 5], [2, 13], [7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 5], [2, 13], [7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 3 true = [[1, 5], [2, 13], [5, 7, 8], [8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [2, 13], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 5 false = [[1], [2, 13], [7, 8], [3, 7, 14], [8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [2, 13], [7, 8], [3, 7, 14], [8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 5 true = [[2, 13], [3, 7, 14], [8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 7, 14], [8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 7 false = [[1, 5], [2, 13], [3, 14], [5, 8], [8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [2, 13], [3, 14], [5, 8], [8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 7 true = [[1, 5], [2, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [2, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 8 false = [[1, 5], [2, 13], [5, 7], [13, 14], [3, 7, 14]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [2, 13], [5, 7], [13, 14], [3, 7, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 8 true = [[1, 5], [2, 13], [3, 7, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [2, 13], [3, 7, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 13 false = [[2], [1, 5], [8, 14], [3, 7, 14], [5, 7, 8]] := rfl
  have hn0_13 : isNormCNF [[2], [1, 5], [8, 14], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 13 true = [[1, 5], [3, 7, 14], [5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 14 false = [[1, 5], [2, 13], [3, 7], [8, 13], [5, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[1, 5], [2, 13], [3, 7], [8, 13], [5, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] 14 true = [[1, 5], [2, 13], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [2, 13], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_8074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8071) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8074) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8074)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8081) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8081) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8081) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8081) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8084) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8081) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8080) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8081) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8081)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8087) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8087) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8087) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8087) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8086) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8087) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8105)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8077)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8110) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8077)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8084) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8077)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8077)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8110) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8084) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8096)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8110) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8084) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8110) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8110)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8084) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8084) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8084)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8112 : FcLB (evalCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8111

theorem s_K5_p_8113 : FcLB (evalCNF [[2, 12], [4, 8, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7404

theorem s_K5_p_8114 : FcLB (evalCNF [[5], [2, 12], [4, 8, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8113

theorem s_K5_p_8115 : FcLB (evalCNF [[8, 14], [5, 7, 8], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_243

theorem s_K5_p_8116 : FcLB (evalCNF [[4, 8, 14], [5, 7, 8], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8115

theorem s_K5_p_8117 : FcLB (evalCNF [[2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8116

theorem s_K5_p_8118 : FcLB (evalCNF [[7, 8], [4, 8, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_243

theorem s_K5_p_8119 : FcLB (evalCNF [[2, 12], [7, 8], [4, 8, 14], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8118

theorem s_K5_p_8120 : FcLB (evalCNF [[1], [2, 12], [7, 8], [4, 8, 14], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8119

theorem s_K5_p_8121 : FcLB (evalCNF [[1, 5], [4, 8], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8122 : FcLB (evalCNF [[1, 5], [4, 8, 14], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8121

theorem s_K5_p_8123 : FcLB (evalCNF [[12], [1, 5], [4, 8, 14], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8122

theorem s_K5_p_8124 : FcLB (evalCNF [[1, 5], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8116

theorem s_K5_p_8125 : FcLB (evalCNF [[1, 5], [7, 14], [4, 8, 14], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8065

theorem s_K5_p_8126 : FcLB (evalCNF [[2], [1, 5], [7, 14], [4, 8, 14], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8125

theorem s_K5_p_8127 : FcLB (evalCNF [[2, 12], [8, 14], [5, 7, 8], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8115

theorem s_K5_p_8128 : FcLB (evalCNF [[1, 5], [2, 12], [8, 14], [5, 7, 8], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8127

theorem s_K5_p_8129 : FcLB (evalCNF [[1, 5], [2, 12], [5, 7, 8], [7, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8130 : FcLB (evalCNF [[4, 14], [5, 7], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8131 : FcLB (evalCNF [[2, 12], [5, 7], [7, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8132 : FcLB (evalCNF [[4, 14], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6304

theorem s_K5_p_8133 : FcLB (evalCNF [[12], [4, 14], [5, 7]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8132

theorem s_K5_p_8134 : FcLB (evalCNF [[2, 12], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6307

theorem s_K5_p_8135 : FcLB (evalCNF [[14], [2, 12], [5, 7]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8134

theorem s_K5_p_8136 : FcLB (evalCNF [[12], [14], [5, 7]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_365

theorem s_K5_p_8137 : FcLB (evalCNF [[2, 12], [4, 14], [5, 7], [7, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8130 s_K5_p_8131 s_K5_p_8133 s_K5_p_8135 s_K5_p_8136

theorem s_K5_p_8138 : FcLB (evalCNF [[1, 5], [2, 12], [4, 14], [5, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8137

theorem s_K5_p_8139 : FcLB (evalCNF [[4, 8], [7, 12], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8140 : FcLB (evalCNF [[1, 5], [7, 12], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8141 : FcLB (evalCNF [[4], [7, 12]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_262

theorem s_K5_p_8142 : FcLB (evalCNF [[4, 8], [7, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8141

theorem s_K5_p_8143 : FcLB (evalCNF [[5], [4, 8], [7, 12]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8142

theorem s_K5_p_8144 : FcLB (evalCNF [[1, 5], [7, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2001

theorem s_K5_p_8145 : FcLB (evalCNF [[8], [1, 5], [7, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8144

theorem s_K5_p_8146 : FcLB (evalCNF [[8], [7, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_262

theorem s_K5_p_8147 : FcLB (evalCNF [[5], [8], [7, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8146

theorem s_K5_p_8148 : FcLB (evalCNF [[1, 5], [4, 8], [7, 12], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_8139 s_K5_p_8140 s_K5_p_8143 s_K5_p_8145 s_K5_p_8147

theorem s_K5_p_8149 : FcLB (evalCNF [[1, 5], [2, 12], [4, 8], [7, 12], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8148

theorem s_K5_p_8150 : FcLB (evalCNF [[2, 12], [8, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8151 : FcLB (evalCNF [[5], [2, 12], [8, 14], [12, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8150

theorem s_K5_p_8152 : FcLB (evalCNF [[2, 12], [5, 8], [8, 14], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8153 : FcLB (evalCNF [[1, 5], [2, 12], [5, 8], [8, 14], [12, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8151 s_K5_p_8152

theorem s_K5_p_8154 : FcLB (evalCNF [[1, 5], [2, 12], [5, 8], [12, 14], [4, 8, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8153

theorem s_K5_p_8155 : FcLB (evalCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]]) 10 :=
  have hn : isNormCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 1 false = [[5], [2, 12], [4, 8, 14], [7, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [2, 12], [4, 8, 14], [7, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 1 true = [[2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 2 false = [[12], [1, 5], [4, 8, 14], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[12], [1, 5], [4, 8, 14], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 2 true = [[1, 5], [4, 8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [4, 8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 4 false = [[1, 5], [2, 12], [8, 14], [5, 7, 8], [7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 5], [2, 12], [8, 14], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 4 true = [[1, 5], [2, 12], [5, 7, 8], [7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [2, 12], [5, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 5 false = [[1], [2, 12], [7, 8], [4, 8, 14], [7, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [2, 12], [7, 8], [4, 8, 14], [7, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 5 true = [[2, 12], [4, 8, 14], [7, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12], [4, 8, 14], [7, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 7 false = [[1, 5], [2, 12], [5, 8], [12, 14], [4, 8, 14]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [2, 12], [5, 8], [12, 14], [4, 8, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 7 true = [[1, 5], [2, 12], [4, 8, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [2, 12], [4, 8, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 8 false = [[1, 5], [2, 12], [4, 14], [5, 7], [7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [2, 12], [4, 14], [5, 7], [7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 8 true = [[1, 5], [2, 12], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [2, 12], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 12 false = [[2], [1, 5], [7, 14], [4, 8, 14], [5, 7, 8]] := rfl
  have hn0_12 : isNormCNF [[2], [1, 5], [7, 14], [4, 8, 14], [5, 7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 12 true = [[1, 5], [4, 8, 14], [5, 7, 8]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [4, 8, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 14 false = [[1, 5], [2, 12], [4, 8], [7, 12], [5, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[1, 5], [2, 12], [4, 8], [7, 12], [5, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [7, 12, 14]] 14 true = [[1, 5], [2, 12], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [2, 12], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 5, 7, 8, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_8117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8114) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8117) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8117)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8124) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8124) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8124) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8124) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8126) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8124) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8123) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8124) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8124)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8129) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8129) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8129) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8129) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8128) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8129) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8149)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8126) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8120) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8149) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8120)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8126) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8154) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8149) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8154)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8126) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8138) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8149) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8138)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8126) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8126) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8149) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8126)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8156 : FcLB (evalCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8155

theorem s_K5_p_8157 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8059

theorem s_K5_p_8158 : FcLB (evalCNF [[1, 5], [2, 12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8157

theorem s_K5_p_8159 : FcLB (evalCNF [[12, 13], [5, 7, 8], [8, 13, 14], [3, 7, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8058

theorem s_K5_p_8160 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [8, 13, 14], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8159

theorem s_K5_p_8161 : FcLB (evalCNF [[1, 5], [2, 12, 13], [5, 7, 8], [8, 13, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8160

theorem s_K5_p_8162 : FcLB (evalCNF [[1, 5], [5, 8], [12, 13], [12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6716

theorem s_K5_p_8163 : FcLB (evalCNF [[1, 5], [5, 8], [12, 13], [3, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8162

theorem s_K5_p_8164 : FcLB (evalCNF [[1, 5], [5, 8], [2, 12, 13], [3, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8163

theorem s_K5_p_8165 : FcLB (evalCNF [[1, 5], [5, 7], [12, 13], [4, 13, 14], [3, 7, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7566

theorem s_K5_p_8166 : FcLB (evalCNF [[1, 5], [5, 7], [2, 12, 13], [4, 13, 14], [3, 7, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8165

theorem s_K5_p_8167 : FcLB (evalCNF [[7, 12], [8, 13], [12, 13], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8168 : FcLB (evalCNF [[1, 5], [7, 12], [8, 13], [12, 13], [5, 7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_415 s_K5_p_8167

theorem s_K5_p_8169 : FcLB (evalCNF [[5], [7, 12], [8, 13]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1225

theorem s_K5_p_8170 : FcLB (evalCNF [[1, 5], [7, 12], [8, 13], [5, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_416 s_K5_p_8098 s_K5_p_8169 s_K5_p_8102 s_K5_p_8103

theorem s_K5_p_8171 : FcLB (evalCNF [[1, 5], [7, 12], [8, 13], [2, 12, 13], [5, 7, 8]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8168 s_K5_p_8170

theorem s_K5_p_8172 : FcLB (evalCNF [[1, 5], [7, 12], [2, 12, 13], [4, 8, 13], [5, 7, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8171

theorem s_K5_p_8173 : FcLB (evalCNF [[1, 5], [2, 12, 13], [3, 7, 12], [4, 8, 13], [5, 7, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8172

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8174 : FcLB (evalCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 13 :=
  have hn : isNormCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 1 false = [[5], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 1 true = [[2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 2 false = [[1, 5], [12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5], [12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 2 true = [[1, 5], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 3 false = [[1, 5], [2, 12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 5], [2, 12, 13], [5, 7, 8], [7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 3 true = [[1, 5], [2, 12, 13], [5, 7, 8], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [2, 12, 13], [5, 7, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 4 false = [[1, 5], [2, 12, 13], [5, 7, 8], [8, 13, 14], [3, 7, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 5], [2, 12, 13], [5, 7, 8], [8, 13, 14], [3, 7, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 4 true = [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 5 false = [[1], [7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [7, 8], [2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 5 true = [[2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 7, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 7 false = [[1, 5], [5, 8], [2, 12, 13], [3, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[1, 5], [5, 8], [2, 12, 13], [3, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 7 true = [[1, 5], [2, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 5], [2, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 8 false = [[1, 5], [5, 7], [2, 12, 13], [4, 13, 14], [3, 7, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [5, 7], [2, 12, 13], [4, 13, 14], [3, 7, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 8 true = [[1, 5], [2, 12, 13], [3, 7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [2, 12, 13], [3, 7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 12 false = [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 12 true = [[1, 5], [5, 7, 8], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [5, 7, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 13 false = [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [3, 7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 5], [2, 12], [4, 8, 14], [5, 7, 8], [3, 7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 13 true = [[1, 5], [5, 7, 8], [3, 7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [5, 7, 8], [3, 7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 14 false = [[1, 5], [2, 12, 13], [3, 7, 12], [4, 8, 13], [5, 7, 8]] := rfl
  have hn0_14 : isNormCNF [[1, 5], [2, 12, 13], [3, 7, 12], [4, 8, 13], [5, 7, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [2, 12, 13], [5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]] 14 true = [[1, 5], [2, 12, 13], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [2, 12, 13], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 7, 8, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8057) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8061) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8061)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8063) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8069) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8069)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_8158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8158) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8158) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8161) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8161) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8161) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_8161) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8062)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8062)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8062)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8062)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8062) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8062)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8164)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8166) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8166)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8112) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8112)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8156) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8173) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8156)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8175 : FcLB (evalCNF [[1, 5], [2, 12, 13], [0, 5, 7, 8], [3, 7, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8174

theorem s_K5_p_8176 : FcLB (evalCNF [[5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8015

theorem s_K5_p_8177 : FcLB (evalCNF [[2, 13], [5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8176

theorem s_K5_p_8178 : FcLB (evalCNF [[3, 7, 14], [5, 7, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_424

theorem s_K5_p_8179 : FcLB (evalCNF [[3, 7, 14], [5, 7, 8], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8178

theorem s_K5_p_8180 : FcLB (evalCNF [[2, 13], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8179

theorem s_K5_p_8181 : FcLB (evalCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6053

theorem s_K5_p_8182 : FcLB (evalCNF [[2], [5, 11], [7, 14], [5, 7, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6053

theorem s_K5_p_8183 : FcLB (evalCNF [[2, 13], [7, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8184 : FcLB (evalCNF [[2, 13], [7, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8183

theorem s_K5_p_8185 : FcLB (evalCNF [[2, 13], [5, 11], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8186 : FcLB (evalCNF [[2, 13], [5, 11], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8185

theorem s_K5_p_8187 : FcLB (evalCNF [[5], [2, 13], [7, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8183

theorem s_K5_p_8188 : FcLB (evalCNF [[7], [2, 13], [5, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8185

theorem s_K5_p_8189 : FcLB (evalCNF [[2], [5, 7], [7, 14]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6051

theorem s_K5_p_8190 : FcLB (evalCNF [[2, 13], [5, 7], [7, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8189

theorem s_K5_p_8191 : FcLB (evalCNF [[2, 13], [7, 14], [5, 7, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8190

theorem s_K5_p_8192 : FcLB (evalCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 2 false = [[13], [5, 11], [7, 14], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[13], [5, 11], [7, 14], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 2 true = [[5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hr0_5 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 5 false = [[11], [2, 13], [7, 8], [7, 14]] := rfl
  have hn0_5 : isNormCNF [[11], [2, 13], [7, 8], [7, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 5 true = [[2, 13], [7, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [7, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 7 false = [[14], [2, 13], [5, 8], [5, 11]] := rfl
  have hn0_7 : isNormCNF [[14], [2, 13], [5, 8], [5, 11]] = true := rfl
  have hr1_7 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 7 true = [[2, 13], [5, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 13], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 8 false = [[2, 13], [5, 7], [5, 11], [7, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[2, 13], [5, 7], [5, 11], [7, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 8 true = [[2, 13], [5, 11], [7, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [5, 11], [7, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 11 false = [[5], [2, 13], [7, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [2, 13], [7, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 11 true = [[2, 13], [7, 14], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [7, 14], [5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 13 false = [[2], [5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 13 true = [[5, 11], [7, 14], [5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[5, 11], [7, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 14 false = [[7], [2, 13], [5, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [2, 13], [5, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [5, 11], [7, 14], [5, 7, 8], [8, 11, 13, 14]] 14 true = [[2, 13], [5, 11], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [5, 11], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 5, 7, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8181) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8181) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8181) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8181) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8181) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_399) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8181) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8181)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2453 rfl (le_of_ble rfl) s_K5_p_8184) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km5 hn hn1_11 hr0_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2453 rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8188) (fg_km5 hn hn1_14 hr0_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2453 rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8184) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8184)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8186)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km5 hn hn1_11 hr0_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6760 rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8186)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km4 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8186)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8188) (fg_km5 hn hn1_14 hr0_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6760 rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8186) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8186)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7380)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7380) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8188) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_7380)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8187) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8188) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8191 rfl (le_of_ble rfl) s_K5_p_8187)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8182) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8188) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8182)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8193 : FcLB (evalCNF [[2, 13], [7, 14], [1, 5, 11], [5, 7, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8192

theorem s_K5_p_8194 : FcLB (evalCNF [[2, 13], [5, 11], [5, 7, 8], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_392

theorem s_K5_p_8195 : FcLB (evalCNF [[2, 13], [1, 5, 11], [5, 7, 8], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8194

theorem s_K5_p_8196 : FcLB (evalCNF [[1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8176

theorem s_K5_p_8197 : FcLB (evalCNF [[2, 13], [3, 14], [5, 8], [1, 5, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6689

theorem s_K5_p_8198 : FcLB (evalCNF [[5, 7], [5, 11], [3, 7, 14], [11, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_7375 s_K5_p_7376

theorem s_K5_p_8199 : FcLB (evalCNF [[2, 13], [5, 7], [5, 11], [3, 7, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8198

theorem s_K5_p_8200 : FcLB (evalCNF [[2, 13], [5, 7], [1, 5, 11], [3, 7, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8199

theorem s_K5_p_8201 : FcLB (evalCNF [[1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8015

theorem s_K5_p_8202 : FcLB (evalCNF [[2], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8201

theorem s_K5_p_8203 : FcLB (evalCNF [[3, 7], [5, 11], [5, 7, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_391

theorem s_K5_p_8204 : FcLB (evalCNF [[2, 13], [3, 7], [5, 11], [5, 7, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8203

theorem s_K5_p_8205 : FcLB (evalCNF [[2, 13], [3, 7], [5, 7, 8], [8, 11, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8206 : FcLB (evalCNF [[3, 7], [1, 5, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8078

theorem s_K5_p_8207 : FcLB (evalCNF [[13], [3, 7], [1, 5, 11], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8206

theorem s_K5_p_8208 : FcLB (evalCNF [[3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8203

theorem s_K5_p_8209 : FcLB (evalCNF [[5, 11], [8, 11], [5, 7, 8]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_8210 : FcLB (evalCNF [[3, 7], [5, 11], [8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8209

theorem s_K5_p_8211 : FcLB (evalCNF [[3, 7], [8, 11], [1, 5, 11], [5, 7, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8210

theorem s_K5_p_8212 : FcLB (evalCNF [[2], [3, 7], [8, 11], [1, 5, 11], [5, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8211

theorem s_K5_p_8213 : FcLB (evalCNF [[2, 13], [1, 5, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2305

theorem s_K5_p_8214 : FcLB (evalCNF [[7], [2, 13], [1, 5, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8213

theorem s_K5_p_8215 : FcLB (evalCNF [[2, 13], [5, 11], [5, 7, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_391

theorem s_K5_p_8216 : FcLB (evalCNF [[2, 13], [1, 5, 11], [5, 7, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8215

theorem s_K5_p_8217 : FcLB (evalCNF [[2, 13], [5, 8], [1, 5, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6681

theorem s_K5_p_8218 : FcLB (evalCNF [[3], [2, 13], [5, 8], [1, 5, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8217

theorem s_K5_p_8219 : FcLB (evalCNF [[3, 7], [5, 7], [5, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8220 : FcLB (evalCNF [[13], [3, 7], [5, 7], [5, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8219

theorem s_K5_p_8221 : FcLB (evalCNF [[3, 7], [5, 7], [5, 11], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_8222 : FcLB (evalCNF [[2, 13], [3, 7], [5, 7], [5, 11], [11, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_8220 s_K5_p_8221

theorem s_K5_p_8223 : FcLB (evalCNF [[2, 13], [3, 7], [5, 7], [11, 13], [1, 5, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8222

theorem s_K5_p_8224 : FcLB (evalCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]]) 10 :=
  have hn : isNormCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 1 false = [[2, 13], [3, 7], [5, 11], [5, 7, 8], [8, 11, 13]] := rfl
  have hr1_1 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 1 true = [[2, 13], [3, 7], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 13], [3, 7], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 2 false = [[13], [3, 7], [1, 5, 11], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[13], [3, 7], [1, 5, 11], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 2 true = [[3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 3 false = [[7], [2, 13], [1, 5, 11], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[7], [2, 13], [1, 5, 11], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 3 true = [[2, 13], [1, 5, 11], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 13], [1, 5, 11], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 5 false = [[1, 11], [2, 13], [3, 7], [7, 8], [8, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [2, 13], [3, 7], [7, 8], [8, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 5 true = [[2, 13], [3, 7], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 7], [8, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 7 false = [[3], [2, 13], [5, 8], [1, 5, 11], [8, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[3], [2, 13], [5, 8], [1, 5, 11], [8, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 7 true = [[2, 13], [1, 5, 11], [8, 11, 13]] := rfl
  have hn1_7 : isNormCNF [[2, 13], [1, 5, 11], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 8 false = [[2, 13], [3, 7], [5, 7], [11, 13], [1, 5, 11]] := rfl
  have hn0_8 : isNormCNF [[2, 13], [3, 7], [5, 7], [11, 13], [1, 5, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 8 true = [[2, 13], [3, 7], [1, 5, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [3, 7], [1, 5, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 11 false = [[1, 5], [2, 13], [3, 7], [8, 13], [5, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [2, 13], [3, 7], [8, 13], [5, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 11 true = [[2, 13], [3, 7], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [3, 7], [5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 13 false = [[2], [3, 7], [8, 11], [1, 5, 11], [5, 7, 8]] := rfl
  have hn0_13 : isNormCNF [[2], [3, 7], [8, 11], [1, 5, 11], [5, 7, 8]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] 13 true = [[3, 7], [1, 5, 11], [5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[3, 7], [1, 5, 11], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8205)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8205)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8205)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8205)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8204) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8205) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8205)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8208) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8208) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8208) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8208) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8208) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8208)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8207) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8212) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8208) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8208)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8216) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8216) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_8216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8216) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8216) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8214) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8216) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8216)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_5007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8223) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5007) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8212) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5007)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8223) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8218) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8212) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8218)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8223) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8223) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8223) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8223) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8212) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8105) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8212) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_8225 : FcLB (evalCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 1 false = [[2, 13], [5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hr1_1 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 1 true = [[2, 13], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 13], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 2 false = [[13], [1, 5, 11], [3, 7, 14], [5, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[13], [1, 5, 11], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 2 true = [[1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 3 false = [[2, 13], [7, 14], [1, 5, 11], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[2, 13], [7, 14], [1, 5, 11], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 3 true = [[2, 13], [1, 5, 11], [5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[2, 13], [1, 5, 11], [5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 5 false = [[1, 11], [2, 13], [7, 8], [3, 7, 14], [8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [2, 13], [7, 8], [3, 7, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 5 true = [[2, 13], [3, 7, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 7, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 7 false = [[2, 13], [3, 14], [5, 8], [1, 5, 11], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[2, 13], [3, 14], [5, 8], [1, 5, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 7 true = [[2, 13], [1, 5, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 13], [1, 5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 8 false = [[2, 13], [5, 7], [1, 5, 11], [3, 7, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[2, 13], [5, 7], [1, 5, 11], [3, 7, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 8 true = [[2, 13], [1, 5, 11], [3, 7, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [1, 5, 11], [3, 7, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 11 false = [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [2, 13], [3, 7, 14], [5, 7, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 11 true = [[2, 13], [3, 7, 14], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 13 false = [[2], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 13 true = [[1, 5, 11], [3, 7, 14], [5, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 11], [3, 7, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 14 false = [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[2, 13], [3, 7], [1, 5, 11], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [8, 11, 13, 14]] 14 true = [[2, 13], [1, 5, 11], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [1, 5, 11], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_8180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4942)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8177) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8180) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8180)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_8196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km3 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_8196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_8196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8196) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8196)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_8195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_8193) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8195) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_4942)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_4942)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4942)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4942)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4942) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4942)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8197)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8200) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8111) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8111)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8202) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8224) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8202)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_8226 : FcLB (evalCNF [[2, 13], [1, 5, 11], [3, 7, 14], [5, 7, 8], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8225

theorem s_K5_p_8227 : FcLB (evalCNF [[2, 13], [1, 5, 11], [3, 7, 14], [0, 5, 7, 8], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8226

theorem s_K5_p_8228 : FcLB (evalCNF [[5, 11], [5, 7, 8], [7, 12, 14], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6054

theorem s_K5_p_8229 : FcLB (evalCNF [[2, 12], [5, 11], [5, 7, 8], [7, 12, 14], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8228

theorem s_K5_p_8230 : FcLB (evalCNF [[2, 12], [1, 5, 11], [5, 7, 8], [7, 12, 14], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8229

theorem s_K5_p_8231 : FcLB (evalCNF [[2, 12], [5, 11], [7, 12, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8229

theorem s_K5_p_8232 : FcLB (evalCNF [[2, 12], [0, 7, 8], [4, 8, 14], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8119

theorem s_K5_p_8233 : FcLB (evalCNF [[2, 12], [0, 7, 8], [7, 12, 14], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8232

theorem s_K5_p_8234 : FcLB (evalCNF [[2, 12], [7, 12, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8233

theorem s_K5_p_8235 : FcLB (evalCNF [[1, 5, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6808

theorem s_K5_p_8236 : FcLB (evalCNF [[12], [1, 5, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8235

theorem s_K5_p_8237 : FcLB (evalCNF [[1, 5, 11], [5, 7, 8], [7, 12, 14], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8228

theorem s_K5_p_8238 : FcLB (evalCNF [[1, 5, 11], [7, 12, 14], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8237

theorem s_K5_p_8239 : FcLB (evalCNF [[2, 12], [5, 11], [5, 7, 8], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6054

theorem s_K5_p_8240 : FcLB (evalCNF [[2, 12], [1, 5, 11], [5, 7, 8], [7, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8239

theorem s_K5_p_8241 : FcLB (evalCNF [[2, 12], [1, 5, 11], [7, 12, 14], [8, 11, 14], [0, 5, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8240

theorem s_K5_p_8242 : FcLB (evalCNF [[1, 11], [2, 12], [0, 7, 8], [7, 12, 14], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2341

theorem s_K5_p_8243 : FcLB (evalCNF [[2, 12], [0, 5, 7], [1, 5, 11], [4, 11, 14], [7, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7642

theorem s_K5_p_8244 : FcLB (evalCNF [[1, 5], [2, 12], [4, 8, 14], [7, 12, 14], [0, 5, 7, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8155

theorem s_K5_p_8245 : FcLB (evalCNF [[7, 14], [1, 5, 11], [5, 7, 8], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6053 s_K5_p_424

theorem s_K5_p_8246 : FcLB (evalCNF [[7, 14], [1, 5, 11], [5, 7, 8], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8245

theorem s_K5_p_8247 : FcLB (evalCNF [[7, 14], [1, 5, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8246

theorem s_K5_p_8248 : FcLB (evalCNF [[2], [7, 14], [1, 5, 11], [0, 5, 7, 8], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8247

theorem s_K5_p_8249 : FcLB (evalCNF [[12], [5, 11], [8, 11], [5, 7, 8]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8209

end FcKernel.Certs
