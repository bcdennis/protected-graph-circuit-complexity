import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10
import FcKernel.Certs.COVER_M8_c11

namespace FcKernel.Certs

theorem s_COVER_M8_3000 : FcLB (evalCNF [[9], [2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2999

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3001 : FcLB (evalCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 false = [[9], [2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 true = [[2, 3], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 false = [[3], [1, 9], [1, 10], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 9], [1, 10], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 true = [[1, 9], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 false = [[2], [1, 9], [4, 8], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [1, 9], [4, 8], [6, 7], [7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 true = [[1, 9], [6, 7], [7, 8], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [6, 7], [7, 8], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 false = [[1, 9], [2, 3], [3, 8], [5, 9], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 true = [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 false = [[1, 9], [2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[1, 9], [2, 3], [4, 9], [6, 7], [6, 10], [7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 true = [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 false = [[7], [1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 9], [2, 3], [5, 10], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 true = [[1, 9], [2, 3], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [2, 3], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 7 false = [[6], [8], [1, 9], [2, 3], [1, 2, 10], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 9], [2, 3], [1, 2, 10], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 7 true = [[1, 9], [2, 3], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 3], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 false = [[7], [1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 9], [2, 3], [3, 4], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 true = [[1, 9], [2, 3], [6, 7], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [2, 3], [6, 7], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 false = [[1], [2, 3], [4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 3], [4, 5], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 true = [[2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 false = [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 true = [[1, 9], [2, 3], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [2, 3], [6, 7], [7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3000) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2936) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2936)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2940) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2972) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2972) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2972) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2945) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2945)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2972) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2930) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2945) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2930)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2972) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2945)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2975) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2940) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2940) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2940)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2940) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2976) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2940) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2940)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2997) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2912) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2912)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km3 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2930)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2961) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2961)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2930) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2899) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2930)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2995) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2899)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2934)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km4 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2930)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2867) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2947) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2947)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2802) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2963) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2934)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3002 : FcLB (evalCNF [[0, 8], [2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2650

theorem s_COVER_M8_3003 : FcLB (evalCNF [[6], [0, 8], [2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3002

theorem s_COVER_M8_3004 : FcLB (evalCNF [[1, 10], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_561

theorem s_COVER_M8_3005 : FcLB (evalCNF [[3], [1, 10], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3004

theorem s_COVER_M8_3006 : FcLB (evalCNF [[0, 7], [0, 9], [6, 7], [4, 5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1252

theorem s_COVER_M8_3007 : FcLB (evalCNF [[0, 9], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3006

theorem s_COVER_M8_3008 : FcLB (evalCNF [[0, 9], [2, 10], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3007

theorem s_COVER_M8_3009 : FcLB (evalCNF [[7], [3, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_20

theorem s_COVER_M8_3010 : FcLB (evalCNF [[3, 8], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3009

theorem s_COVER_M8_3011 : FcLB (evalCNF [[0], [3, 8], [6, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3010

theorem s_COVER_M8_3012 : FcLB (evalCNF [[0, 9], [3, 8], [6, 7], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2713 s_COVER_M8_1503 s_COVER_M8_3011 s_COVER_M8_1508 s_COVER_M8_1510

theorem s_COVER_M8_3013 : FcLB (evalCNF [[2], [0, 9], [3, 8], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3012

theorem s_COVER_M8_3014 : FcLB (evalCNF [[0, 9], [2, 3], [3, 8], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3012

theorem s_COVER_M8_3015 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 8], [6, 7], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3013 s_COVER_M8_3014

theorem s_COVER_M8_3016 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3015

theorem s_COVER_M8_3017 : FcLB (evalCNF [[7], [0, 9], [4, 8], [4, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2364

theorem s_COVER_M8_3018 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [6, 7], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3017 s_COVER_M8_1517

theorem s_COVER_M8_3019 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3018 s_COVER_M8_2317

theorem s_COVER_M8_3020 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1534 s_COVER_M8_3019

theorem s_COVER_M8_3021 : FcLB (evalCNF [[0, 9], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3020

theorem s_COVER_M8_3022 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 false = [[3], [10], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 2 true = [[3, 8], [6, 7], [6, 10], [7, 8]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 false = [[2], [8], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 3 true = [[2, 10], [6, 7], [6, 10], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 false = [[7], [10], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 6 true = [[2, 3], [2, 10], [3, 8], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [2, 10], [3, 8], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 false = [[6], [8], [2, 3], [2, 10]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [2, 3], [2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 7 true = [[2, 3], [2, 10], [3, 8], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [2, 10], [3, 8], [6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 false = [[3], [7], [2, 10], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [2, 10], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 8 true = [[2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 false = [[2], [6], [3, 8], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [3, 8], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 8], [6, 7], [6, 10], [7, 8]] 10 true = [[2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [2, 3, 6, 7, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_366 rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_353)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_617 rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_360 rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_349)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_363 rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_350)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_357 rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_351)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_617 rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_451) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_605) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_605)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3023 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [6, 7], [7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3022

theorem s_COVER_M8_3024 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3023

theorem s_COVER_M8_3025 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3024

theorem s_COVER_M8_3026 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2780

theorem s_COVER_M8_3027 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3026

theorem s_COVER_M8_3028 : FcLB (evalCNF [[2], [0, 9], [4, 9], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2547

theorem s_COVER_M8_3029 : FcLB (evalCNF [[0, 9], [2, 3], [4, 9], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2543

theorem s_COVER_M8_3030 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [4, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3028 s_COVER_M8_3029

theorem s_COVER_M8_3031 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3030

theorem s_COVER_M8_3032 : FcLB (evalCNF [[3, 4], [4, 5], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3033 : FcLB (evalCNF [[2, 10], [4, 5], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3034 : FcLB (evalCNF [[2], [5], [3, 4]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1756

theorem s_COVER_M8_3035 : FcLB (evalCNF [[3], [10], [4, 5]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1754

theorem s_COVER_M8_3036 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]]) 7 :=
  have hn : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 false = [[3], [10], [4, 5]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 2 true = [[3, 4], [4, 5], [5, 10]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 false = [[2], [4], [5, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [5, 10]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 3 true = [[2, 10], [4, 5], [5, 10]] := rfl
  have hn1_3 : isNormCNF [[2, 10], [4, 5], [5, 10]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 false = [[3], [5], [2, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [2, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 4 true = [[2, 3], [2, 10], [5, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [2, 10], [5, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 false = [[4], [10], [2, 3]] := rfl
  have hn0_5 : isNormCNF [[4], [10], [2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 5 true = [[2, 3], [2, 10], [3, 4]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [2, 10], [3, 4]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 false = [[2], [5], [3, 4]] := rfl
  have hn0_10 : isNormCNF [[2], [5], [3, 4]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [2, 10], [3, 4], [4, 5], [5, 10]] 10 true = [[2, 3], [3, 4], [4, 5]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [3, 4], [4, 5]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 5, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3035 rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3032)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3035 rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3032)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3035 rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3032)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3035 rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3032) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3032)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2703 rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2454)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2702 rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3034 rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3033) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2703 rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2454)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2703 rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2454)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3034 rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2701) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2205)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3037 : FcLB (evalCNF [[2, 3], [2, 10], [4, 5], [5, 10], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3036

theorem s_COVER_M8_3038 : FcLB (evalCNF [[2, 3], [2, 10], [4, 5], [3, 4, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3037

theorem s_COVER_M8_3039 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3038

theorem s_COVER_M8_3040 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3039

theorem s_COVER_M8_3041 : FcLB (evalCNF [[0, 9], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3019

theorem s_COVER_M8_3042 : FcLB (evalCNF [[0, 9], [2, 3], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3041

theorem s_COVER_M8_3043 : FcLB (evalCNF [[9], [2, 3], [2, 10], [3, 8], [6, 7], [7, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3023

theorem s_COVER_M8_3044 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3043 s_COVER_M8_833

theorem s_COVER_M8_3045 : FcLB (evalCNF [[0], [2, 3], [2, 10], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_354

theorem s_COVER_M8_3046 : FcLB (evalCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3045

theorem s_COVER_M8_3047 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 false = [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 true = [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 false = [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 true = [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 false = [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 true = [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 false = [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 true = [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 true = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 false = [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 false = [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 true = [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 false = [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 true = [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2623 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2630 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2855 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2852 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2616 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2855 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3048 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3047

theorem s_COVER_M8_3049 : FcLB (evalCNF [[2], [0, 8], [0, 9], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1833

theorem s_COVER_M8_3050 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [3, 4, 8], [4, 5, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1829

theorem s_COVER_M8_3051 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3049 s_COVER_M8_3050

theorem s_COVER_M8_3052 : FcLB (evalCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3051

theorem s_COVER_M8_3053 : FcLB (evalCNF [[2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2463

theorem s_COVER_M8_3054 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3053

theorem s_COVER_M8_3055 : FcLB (evalCNF [[7], [0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3054

theorem s_COVER_M8_3056 : FcLB (evalCNF [[7], [0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3054

theorem s_COVER_M8_3057 : FcLB (evalCNF [[7], [0, 9], [4, 8], [4, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2545

theorem s_COVER_M8_3058 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [6, 7], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3057 s_COVER_M8_1497

theorem s_COVER_M8_3059 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3058 s_COVER_M8_2389

theorem s_COVER_M8_3060 : FcLB (evalCNF [[0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1619 s_COVER_M8_3059

theorem s_COVER_M8_3061 : FcLB (evalCNF [[2], [0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3060

theorem s_COVER_M8_3062 : FcLB (evalCNF [[7], [0, 9], [2, 3], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2659

theorem s_COVER_M8_3063 : FcLB (evalCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3062

theorem s_COVER_M8_3064 : FcLB (evalCNF [[3], [0, 7], [2, 10], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2603

theorem s_COVER_M8_3065 : FcLB (evalCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3064

theorem s_COVER_M8_3066 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
  have hn : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 false = [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [2, 3], [2, 10], [3, 4], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 0 true = [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 false = [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 7], [0, 9], [4, 9], [6, 7]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 2 true = [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 false = [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 3 true = [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [2, 10], [4, 9], [6, 7], [6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 false = [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 4 true = [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 6 true = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 false = [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 10]] := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 false = [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [2, 3], [2, 10], [6, 7], [6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 9 true = [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [2, 3], [2, 10], [3, 4], [6, 7], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 false = [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [6], [0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]] 10 true = [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [0, 9], [2, 3], [3, 4], [4, 9], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2860 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3065 rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3063 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2663 rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2656)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2656) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3063 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2671 rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2661) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2661)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3067 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3066

theorem s_COVER_M8_3068 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [6, 10], [7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1332

theorem s_COVER_M8_3069 : FcLB (evalCNF [[2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3068

theorem s_COVER_M8_3070 : FcLB (evalCNF [[9], [2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3069

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3071 : FcLB (evalCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 false = [[9], [2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [2, 10], [6, 7], [7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 true = [[2, 3], [2, 10], [6, 7], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [2, 10], [6, 7], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 false = [[3], [10], [0, 9], [6, 7], [0, 7, 8], [4, 5, 9]] := rfl
  have hn0_2 : isNormCNF [[3], [10], [0, 9], [6, 7], [0, 7, 8], [4, 5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 true = [[0, 9], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 false = [[2], [0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 9], [4, 8], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 true = [[0, 9], [2, 10], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [2, 10], [6, 7], [0, 7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 false = [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 true = [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 false = [[0, 9], [2, 3], [2, 10], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]] := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 true = [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8]] := rfl
  have hr0_6 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 false = [[7], [0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 9], [2, 3], [2, 10], [5, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 true = [[0, 9], [2, 3], [2, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [2, 3], [2, 10], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 7 false = [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 7 true = [[0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 false = [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [6, 7], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 true = [[0, 9], [2, 3], [2, 10], [6, 7], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 3], [2, 10], [6, 7], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 false = [[0], [2, 3], [2, 10], [4, 5], [6, 7], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 3], [2, 10], [4, 5], [6, 7], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 true = [[2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 false = [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[2], [0, 9], [5, 6], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 true = [[0, 9], [2, 3], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [2, 3], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3070) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3027) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3027)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3061) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3008) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3021) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3021)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km4 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3021)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3031) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3031)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3040) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3021) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3021)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km4 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3021)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3061) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3008)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3031) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3031)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3040) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3040)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3061) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3008)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3055) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3044) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3067) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3016) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3016)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3031) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3031) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3056) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3031) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3031)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3052) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3040)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3048) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2782) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3025)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2497) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3042)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3072 : FcLB (evalCNF [[2, 3], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2994

theorem s_COVER_M8_3073 : FcLB (evalCNF [[7], [2, 3], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]]) 13 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3072

theorem s_COVER_M8_3074 : FcLB (evalCNF [[4, 8], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3060

theorem s_COVER_M8_3075 : FcLB (evalCNF [[2], [4, 8], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3074

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3076 : FcLB (evalCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]]) 16 :=
  have hn : isNormCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 false = [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 3], [6, 7], [7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 0 true = [[2, 3], [6, 7], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [6, 7], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 false = [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [2, 10], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 1 true = [[2, 3], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [6, 7], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 false = [[3], [1, 10], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [1, 10], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 2 true = [[6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 false = [[2], [4, 8], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hr1_3 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 3 true = [[6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hr0_4 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 false = [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_4 : isNormCNF [[2, 3], [3, 8], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 4 true = [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 false = [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 5 true = [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr0_6 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 false = [[7], [2, 3], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [2, 3], [5, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 6 true = [[2, 3], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[2, 3], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 7 false = [[6], [0, 8], [2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 8], [2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 7 true = [[2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 3], [0, 1, 9], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 false = [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [2, 3], [3, 4], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 8 true = [[2, 3], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [6, 7], [0, 1, 9], [1, 2, 10], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 false = [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [2, 3], [4, 5], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 9 true = [[2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [6, 7], [0, 7, 8], [1, 2, 10], [3, 4, 8], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 false = [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_10 : isNormCNF [[1, 2], [2, 3], [5, 6], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_10 : restrictCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [1, 2, 10], [3, 4, 8], [4, 5, 9], [5, 6, 10]] 10 true = [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_10 : isNormCNF [[2, 3], [6, 7], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3001)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km4 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km4 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km4 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2680)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3075) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2695) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2695)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_602)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_602) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2679)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2679) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2470) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3073) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2470)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2467) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3003) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2467)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2803)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2894) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2803) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2501)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3077 : FcLB (evalCNF [[4], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1197

theorem s_COVER_M8_3078 : FcLB (evalCNF [[3, 4], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1201

theorem s_COVER_M8_3079 : FcLB (evalCNF [[3, 4], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3077 s_COVER_M8_3078

theorem s_COVER_M8_3080 : FcLB (evalCNF [[4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3079

theorem s_COVER_M8_3081 : FcLB (evalCNF [[1, 10], [4, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3082 : FcLB (evalCNF [[9], [1, 10]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_502

theorem s_COVER_M8_3083 : FcLB (evalCNF [[1, 10], [4, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3082

theorem s_COVER_M8_3084 : FcLB (evalCNF [[0], [1, 10], [4, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3083

theorem s_COVER_M8_3085 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3081 s_COVER_M8_1392 s_COVER_M8_3084 s_COVER_M8_1398 s_COVER_M8_1400

theorem s_COVER_M8_3086 : FcLB (evalCNF [[6], [0, 8], [1, 10], [4, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3085

theorem s_COVER_M8_3087 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3085

theorem s_COVER_M8_3088 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3086 s_COVER_M8_3087

theorem s_COVER_M8_3089 : FcLB (evalCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3088

theorem s_COVER_M8_3090 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1849

theorem s_COVER_M8_3091 : FcLB (evalCNF [[0, 8], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3090

theorem s_COVER_M8_3092 : FcLB (evalCNF [[0, 8], [3, 11], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3093 : FcLB (evalCNF [[8], [3, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1726

theorem s_COVER_M8_3094 : FcLB (evalCNF [[0, 8], [3, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3093

theorem s_COVER_M8_3095 : FcLB (evalCNF [[4], [0, 8], [3, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3094

theorem s_COVER_M8_3096 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3092 s_COVER_M8_1366 s_COVER_M8_3095 s_COVER_M8_1708 s_COVER_M8_1709

theorem s_COVER_M8_3097 : FcLB (evalCNF [[6], [0, 8], [3, 11], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3096

theorem s_COVER_M8_3098 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3096

theorem s_COVER_M8_3099 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3097 s_COVER_M8_3098

theorem s_COVER_M8_3100 : FcLB (evalCNF [[0, 8], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3099

theorem s_COVER_M8_3101 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2649

theorem s_COVER_M8_3102 : FcLB (evalCNF [[0, 8], [4, 9], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3101

theorem s_COVER_M8_3103 : FcLB (evalCNF [[9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1201

theorem s_COVER_M8_3104 : FcLB (evalCNF [[1, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1197

theorem s_COVER_M8_3105 : FcLB (evalCNF [[1, 9], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3103 s_COVER_M8_3104

theorem s_COVER_M8_3106 : FcLB (evalCNF [[4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3105

theorem s_COVER_M8_3107 : FcLB (evalCNF [[0], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1201

theorem s_COVER_M8_3108 : FcLB (evalCNF [[0, 1], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1197

theorem s_COVER_M8_3109 : FcLB (evalCNF [[0, 1], [0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3107 s_COVER_M8_3108

theorem s_COVER_M8_3110 : FcLB (evalCNF [[0, 8], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3109

theorem s_COVER_M8_3111 : FcLB (evalCNF [[0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1203

theorem s_COVER_M8_3112 : FcLB (evalCNF [[0, 8], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2650

theorem s_COVER_M8_3113 : FcLB (evalCNF [[8], [1, 9], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3105

theorem s_COVER_M8_3114 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [4, 9], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1713 s_COVER_M8_1402

theorem s_COVER_M8_3115 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3114 s_COVER_M8_3085

theorem s_COVER_M8_3116 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3115

theorem s_COVER_M8_3117 : FcLB (evalCNF [[3, 11], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3118 : FcLB (evalCNF [[4], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3117

theorem s_COVER_M8_3119 : FcLB (evalCNF [[3, 4], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3120 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3118 s_COVER_M8_3119

theorem s_COVER_M8_3121 : FcLB (evalCNF [[3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3120

theorem s_COVER_M8_3122 : FcLB (evalCNF [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3121

theorem s_COVER_M8_3123 : FcLB (evalCNF [[0, 8], [0, 9], [3, 11], [4, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2647 s_COVER_M8_1365

theorem s_COVER_M8_3124 : FcLB (evalCNF [[3, 11], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3125 : FcLB (evalCNF [[3, 11], [4, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1727

theorem s_COVER_M8_3126 : FcLB (evalCNF [[8], [3, 11], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3125

theorem s_COVER_M8_3127 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3124 s_COVER_M8_1483 s_COVER_M8_3126 s_COVER_M8_1489 s_COVER_M8_1490

theorem s_COVER_M8_3128 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3123 s_COVER_M8_3127

theorem s_COVER_M8_3129 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [6, 11], [0, 1, 9], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3128

theorem s_COVER_M8_3130 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3115

theorem s_COVER_M8_3131 : FcLB (evalCNF [[1, 10], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3132 : FcLB (evalCNF [[9], [1, 10], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3131

theorem s_COVER_M8_3133 : FcLB (evalCNF [[1, 9], [1, 10], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3134 : FcLB (evalCNF [[1, 9], [1, 10], [4, 9], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3132 s_COVER_M8_3133

theorem s_COVER_M8_3135 : FcLB (evalCNF [[1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3134

theorem s_COVER_M8_3136 : FcLB (evalCNF [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3135

theorem s_COVER_M8_3137 : FcLB (evalCNF [[6], [0, 8], [3, 11], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3127

theorem s_COVER_M8_3138 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3127

theorem s_COVER_M8_3139 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3137 s_COVER_M8_3138

theorem s_COVER_M8_3140 : FcLB (evalCNF [[0], [1, 10], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3131

theorem s_COVER_M8_3141 : FcLB (evalCNF [[0, 1], [1, 10], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3142 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3140 s_COVER_M8_3141

theorem s_COVER_M8_3143 : FcLB (evalCNF [[0, 8], [1, 10], [6, 10], [6, 11], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3142

theorem s_COVER_M8_3144 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3143

theorem s_COVER_M8_3145 : FcLB (evalCNF [[1, 10], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3146 : FcLB (evalCNF [[3], [1, 10], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3145

theorem s_COVER_M8_3147 : FcLB (evalCNF [[1, 10], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3148 : FcLB (evalCNF [[1, 10], [3, 4], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3146 s_COVER_M8_3147

theorem s_COVER_M8_3149 : FcLB (evalCNF [[1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [6, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3148

theorem s_COVER_M8_3150 : FcLB (evalCNF [[0], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [6, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3149

theorem s_COVER_M8_3151 : FcLB (evalCNF [[0, 8], [3, 11], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3152 : FcLB (evalCNF [[3, 11], [4, 9], [3, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3153 : FcLB (evalCNF [[0, 8], [3, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_938

theorem s_COVER_M8_3154 : FcLB (evalCNF [[4], [0, 8], [3, 11]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3153

theorem s_COVER_M8_3155 : FcLB (evalCNF [[3, 11], [4, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1375

theorem s_COVER_M8_3156 : FcLB (evalCNF [[8], [3, 11], [4, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3155

theorem s_COVER_M8_3157 : FcLB (evalCNF [[4], [8], [3, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3093

theorem s_COVER_M8_3158 : FcLB (evalCNF [[0, 8], [3, 11], [4, 9], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3151 s_COVER_M8_3152 s_COVER_M8_3154 s_COVER_M8_3156 s_COVER_M8_3157

theorem s_COVER_M8_3159 : FcLB (evalCNF [[1], [0, 8], [3, 11], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3158

theorem s_COVER_M8_3160 : FcLB (evalCNF [[1], [6], [0, 8], [3, 11], [4, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3159

theorem s_COVER_M8_3161 : FcLB (evalCNF [[0, 8], [0, 9], [3, 11], [4, 9], [3, 4, 8]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_2516 s_COVER_M8_1385

theorem s_COVER_M8_3162 : FcLB (evalCNF [[0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3161

theorem s_COVER_M8_3163 : FcLB (evalCNF [[10], [0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3162

theorem s_COVER_M8_3164 : FcLB (evalCNF [[3, 11], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3165 : FcLB (evalCNF [[1], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3164

theorem s_COVER_M8_3166 : FcLB (evalCNF [[1, 10], [3, 11], [6, 10], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3167 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3165 s_COVER_M8_3166

theorem s_COVER_M8_3168 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3167

theorem s_COVER_M8_3169 : FcLB (evalCNF [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3168

theorem s_COVER_M8_3170 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3146 s_COVER_M8_3147

theorem s_COVER_M8_3171 : FcLB (evalCNF [[0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3170

theorem s_COVER_M8_3172 : FcLB (evalCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3171

theorem s_COVER_M8_3173 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [4, 9], [0, 1, 9]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1847 s_COVER_M8_1478

theorem s_COVER_M8_3174 : FcLB (evalCNF [[0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3173

theorem s_COVER_M8_3175 : FcLB (evalCNF [[11], [0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3174

theorem s_COVER_M8_3176 : FcLB (evalCNF [[0, 8], [1, 10], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3177 : FcLB (evalCNF [[0, 8], [1, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_503

theorem s_COVER_M8_3178 : FcLB (evalCNF [[9], [0, 8], [1, 10]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3177

theorem s_COVER_M8_3179 : FcLB (evalCNF [[0, 8], [1, 10], [4, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3176 s_COVER_M8_1465 s_COVER_M8_3178 s_COVER_M8_1636 s_COVER_M8_1637

theorem s_COVER_M8_3180 : FcLB (evalCNF [[3], [0, 8], [1, 10], [4, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3179

theorem s_COVER_M8_3181 : FcLB (evalCNF [[3], [6], [0, 8], [1, 10], [4, 9], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3180

theorem s_COVER_M8_3182 : FcLB (evalCNF [[10], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1466

theorem s_COVER_M8_3183 : FcLB (evalCNF [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3182

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3184 : FcLB (evalCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 0 false = [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 0 true = [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 1 false = [[10], [0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 1 true = [[0, 8], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 11], [4, 9], [6, 10], [6, 11], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 3 false = [[11], [0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]] := rfl
  have hn0_3 : isNormCNF [[11], [0, 8], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 3 true = [[0, 8], [1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [1, 10], [4, 9], [6, 10], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 4 false = [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[9], [0, 8], [1, 10], [3, 8], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 4 true = [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 6 false = [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 6 true = [[0, 8], [1, 10], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 8 false = [[0], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [6, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [6, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 8 true = [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [1, 10], [3, 11], [6, 10], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 8], [1, 10], [3, 11], [6, 10], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 9 true = [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 10], [6, 11], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 10 false = [[1], [6], [0, 8], [3, 11], [4, 9], [3, 4, 8]] := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 10 true = [[0, 8], [3, 11], [4, 9], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 11 false = [[3], [6], [0, 8], [1, 10], [4, 9], [0, 1, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [0, 8], [1, 10], [4, 9], [0, 1, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] 11 true = [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [1, 10], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3139) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3122) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3122) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3136) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3169) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3122) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3139) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3139) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3139) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3139) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3163) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3139) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3139)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3175) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3175) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3088) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3136) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3175) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3175) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3088) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3136) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3172) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3144) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3183) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3116) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3116)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3136) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3150) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3136) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3136)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3181) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3130)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3160) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3129) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3129)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3185 : FcLB (evalCNF [[4], [0, 1], [0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3109

theorem s_COVER_M8_3186 : FcLB (evalCNF [[0], [3, 4], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3079

theorem s_COVER_M8_3187 : FcLB (evalCNF [[0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3123

theorem s_COVER_M8_3188 : FcLB (evalCNF [[10], [0, 8], [0, 9], [3, 11], [4, 9], [6, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3187

theorem s_COVER_M8_3189 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [2, 10], [4, 9], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2648

theorem s_COVER_M8_3190 : FcLB (evalCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [4, 9], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3189

theorem s_COVER_M8_3191 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9], [6, 10], [6, 11], [3, 4, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3192 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [3, 4, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3193 : FcLB (evalCNF [[10], [0, 8], [0, 9], [4, 9], [3, 4, 8]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1385

theorem s_COVER_M8_3194 : FcLB (evalCNF [[0, 8], [0, 9], [4, 9], [6, 10], [3, 4, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3193

theorem s_COVER_M8_3195 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 11) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3188 s_COVER_M8_3190 s_COVER_M8_3191 s_COVER_M8_3192 s_COVER_M8_3194

theorem s_COVER_M8_3196 : FcLB (evalCNF [[1], [2, 11], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1195

theorem s_COVER_M8_3197 : FcLB (evalCNF [[2, 11], [6, 10], [6, 11], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3198 : FcLB (evalCNF [[0, 1], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3196 s_COVER_M8_3197

theorem s_COVER_M8_3199 : FcLB (evalCNF [[0, 1], [0, 8], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3198

theorem s_COVER_M8_3200 : FcLB (evalCNF [[4], [0, 1], [0, 8], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3199

theorem s_COVER_M8_3201 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3196 s_COVER_M8_3197

theorem s_COVER_M8_3202 : FcLB (evalCNF [[1, 9], [2, 11], [4, 9], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3201

theorem s_COVER_M8_3203 : FcLB (evalCNF [[8], [1, 9], [2, 11], [4, 9], [6, 10], [6, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3202

theorem s_COVER_M8_3204 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3205 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3206 : FcLB (evalCNF [[4], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1199

theorem s_COVER_M8_3207 : FcLB (evalCNF [[2, 11], [4, 8], [6, 10], [6, 11], [1, 2, 10]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3206

theorem s_COVER_M8_3208 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 0) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3200 s_COVER_M8_3203 s_COVER_M8_3204 s_COVER_M8_3205 s_COVER_M8_3207

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_3209 : FcLB (evalCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 14 :=
  have hn : isNormCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 0 false = [[8], [1, 9], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 0 true = [[4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_0 : isNormCNF [[4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 1 false = [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [0, 9], [2, 10], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 1 true = [[0, 8], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 2 false = [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 2 true = [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 3 false = [[0, 8], [2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hr1_3 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 3 true = [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hr0_4 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 4 false = [[9], [0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_4 : isNormCNF [[9], [0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 4 true = [[0, 8], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 8], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 6 false = [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [11], [0, 8], [4, 9], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 6 true = [[0, 8], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 8 false = [[0], [3, 4], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_8 : isNormCNF [[0], [3, 4], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 8 true = [[4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_8 : isNormCNF [[4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 9 false = [[4], [0, 1], [0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 9 true = [[0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 10 false = [[6], [0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 8], [1, 2], [4, 9], [0, 1, 9], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 10 true = [[0, 8], [4, 9], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [4, 9], [6, 11], [0, 1, 9], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 11 false = [[6], [0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [2, 3], [4, 9], [0, 1, 9], [1, 2, 10], [3, 4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]] 11 true = [[0, 8], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3080) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_3080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3080) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3080)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3080) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3080) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3080) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3080)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3113) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3080) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3080)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_3100)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3100) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3100)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3106) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3100) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3100)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3195) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3100) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3100)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km4 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3112) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3106) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3111)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3091)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3208) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3089) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3089)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3110) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3110)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3106) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3111) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3185) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3111)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3091) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3091)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3106) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3106) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3106)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3091) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2651) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3091)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1851) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3102) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3102)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_3210 : FcLB (evalCNF [[3, 11], [5, 6], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3211 : FcLB (evalCNF [[3], [5], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_897

theorem s_COVER_M8_3212 : FcLB (evalCNF [[4], [6], [3, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1917

theorem s_COVER_M8_3213 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]]) 7 :=
  have hn : isNormCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 false = [[4], [11], [5, 6]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 3 true = [[4, 5], [5, 6], [6, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 5], [5, 6], [6, 11]] = true := rfl
  have hr0_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 false = [[3], [5], [6, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [5], [6, 11]] = true := rfl
  have hr1_4 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 4 true = [[3, 11], [5, 6], [6, 11]] := rfl
  have hn1_4 : isNormCNF [[3, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 false = [[4], [6], [3, 11]] := rfl
  have hn0_5 : isNormCNF [[4], [6], [3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 5 true = [[3, 4], [3, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[3, 4], [3, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 false = [[5], [11], [3, 4]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [3, 4]] = true := rfl
  have hr1_6 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 6 true = [[3, 4], [3, 11], [4, 5]] := rfl
  have hn1_6 : isNormCNF [[3, 4], [3, 11], [4, 5]] = true := rfl
  have hr0_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 false = [[3], [6], [4, 5]] := rfl
  have hn0_11 : isNormCNF [[3], [6], [4, 5]] = true := rfl
  have hr1_11 : restrictCNF [[3, 4], [3, 11], [4, 5], [5, 6], [6, 11]] 11 true = [[3, 4], [4, 5], [5, 6]] := rfl
  cnf_first_gate (vs := [3, 4, 5, 6, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3212 rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1724) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3211 rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_3210)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3210) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1757 rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1750)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1752) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1755 rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1750) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1751)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_3214 : FcLB (evalCNF [[3, 11], [4, 5], [5, 6], [6, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3213

theorem s_COVER_M8_3215 : FcLB (evalCNF [[4, 5], [5, 6], [6, 11], [2, 3, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3214

theorem s_COVER_M8_3216 : FcLB (evalCNF [[4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3215

theorem s_COVER_M8_3217 : FcLB (evalCNF [[0, 8], [4, 5], [6, 11], [2, 3, 11], [3, 4, 8], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3216

theorem s_COVER_M8_3218 : FcLB (evalCNF [[1, 10], [4, 5], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3219 : FcLB (evalCNF [[4, 5], [6, 11], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3220 : FcLB (evalCNF [[5], [1, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_305

theorem s_COVER_M8_3221 : FcLB (evalCNF [[1, 10], [4, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3220

theorem s_COVER_M8_3222 : FcLB (evalCNF [[6], [1, 10], [4, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3221

theorem s_COVER_M8_3223 : FcLB (evalCNF [[4, 5], [6, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_909

theorem s_COVER_M8_3224 : FcLB (evalCNF [[10], [4, 5], [6, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3223

theorem s_COVER_M8_3225 : FcLB (evalCNF [[6], [10], [4, 5]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2455

theorem s_COVER_M8_3226 : FcLB (evalCNF [[1, 10], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3218 s_COVER_M8_3219 s_COVER_M8_3222 s_COVER_M8_3224 s_COVER_M8_3225

theorem s_COVER_M8_3227 : FcLB (evalCNF [[0], [1, 10], [4, 5], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3226

theorem s_COVER_M8_3228 : FcLB (evalCNF [[0, 1], [1, 10], [4, 5], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3226

theorem s_COVER_M8_3229 : FcLB (evalCNF [[0, 1], [0, 8], [1, 10], [4, 5], [6, 11], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3227 s_COVER_M8_3228

theorem s_COVER_M8_3230 : FcLB (evalCNF [[0, 1], [0, 8], [4, 5], [6, 11], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3229

theorem s_COVER_M8_3231 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [5, 6, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3232 : FcLB (evalCNF [[3, 4], [4, 5], [6, 11], [5, 6, 10]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3233 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [2, 3, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3234 : FcLB (evalCNF [[2, 10], [4, 5], [5, 6, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3235 : FcLB (evalCNF [[2, 10], [4, 5]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_822

theorem s_COVER_M8_3236 : FcLB (evalCNF [[6], [2, 10], [4, 5]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3235

theorem s_COVER_M8_3237 : FcLB (evalCNF [[2, 10], [4, 5], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3234 s_COVER_M8_3219 s_COVER_M8_3236 s_COVER_M8_3224 s_COVER_M8_3225

theorem s_COVER_M8_3238 : FcLB (evalCNF [[3, 4], [4, 5], [6, 11], [2, 3, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3239 : FcLB (evalCNF [[3, 4], [3, 11], [4, 5], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3240 : FcLB (evalCNF [[10], [3, 4], [3, 11], [4, 5], [6, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3239

theorem s_COVER_M8_3241 : FcLB (evalCNF [[2, 3], [2, 10], [3, 4], [4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3242 : FcLB (evalCNF [[6], [2, 3], [2, 10], [3, 4], [4, 5]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3241

theorem s_COVER_M8_3243 : FcLB (evalCNF [[4], [2, 10], [2, 11], [6, 11], [5, 6, 10]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_853

theorem s_COVER_M8_3244 : FcLB (evalCNF [[3, 4], [4, 5], [5, 6], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3245 : FcLB (evalCNF [[2], [3, 4], [4, 5], [5, 6], [6, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3244

theorem s_COVER_M8_3246 : FcLB (evalCNF [[2, 10], [3, 4], [4, 5], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3247 : FcLB (evalCNF [[11], [2, 10], [3, 4], [4, 5], [5, 10]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3246

theorem s_COVER_M8_3248 : FcLB (evalCNF [[3, 4], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_3249 : FcLB (evalCNF [[3, 4], [6, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1730

end FcKernel.Certs
