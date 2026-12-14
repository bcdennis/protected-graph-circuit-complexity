import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c3
import FcKernel.Certs.COVER_M8_c4
import FcKernel.Certs.COVER_M8_c5
import FcKernel.Certs.COVER_M8_c6
import FcKernel.Certs.COVER_M8_c7
import FcKernel.Certs.COVER_M8_c8
import FcKernel.Certs.COVER_M8_c9
import FcKernel.Certs.COVER_M8_c10
import FcKernel.Certs.COVER_M8_c11
import FcKernel.Certs.COVER_M8_c12
import FcKernel.Certs.COVER_M8_c14
import FcKernel.Certs.COVER_M8_c15
import FcKernel.Certs.COVER_M8_c16
import FcKernel.Certs.COVER_M8_c17
import FcKernel.Certs.COVER_M8_c18
import FcKernel.Certs.COVER_M8_c19

namespace FcKernel.Certs

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5000 : FcLB (evalCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]]) 16 :=
  have hn : isNormCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 0 false = [[1, 9], [1, 10], [3, 11], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [1, 10], [3, 11], [7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 0 true = [[1, 10], [3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 11], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 1 false = [[10], [0, 9], [3, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 9], [3, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 1 true = [[3, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 11], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 3 false = [[11], [1, 10], [4, 8], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[11], [1, 10], [4, 8], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 3 true = [[1, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 10], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 4 false = [[1, 10], [3, 8], [3, 11], [5, 9], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hr1_4 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 4 true = [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 5 false = [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_5 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 5 true = [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 6 false = [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn0_6 : isNormCNF [[1, 10], [3, 11], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 6 true = [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 7 false = [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 10], [3, 11], [6, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 7 true = [[1, 10], [3, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [3, 11], [0, 1, 9], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 8 false = [[0, 7], [1, 10], [3, 4], [3, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 10], [3, 4], [3, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 8 true = [[1, 10], [3, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [0, 1, 9], [4, 5, 9], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 9 false = [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 10], [3, 11], [4, 5], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 9 true = [[1, 10], [3, 11], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 10], [3, 11], [0, 7, 8], [3, 4, 8], [5, 6, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 10 false = [[1], [3, 11], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn0_10 : isNormCNF [[1], [3, 11], [5, 6], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 10 true = [[3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 11 false = [[3], [1, 10], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn0_11 : isNormCNF [[3], [1, 10], [6, 7], [0, 1, 9], [0, 7, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 10], [3, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10], [6, 7, 11]] 11 true = [[1, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [4, 5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km3 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km3 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km3 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4996) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4982) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4768)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4768) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4999 rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4832) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4994) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4988) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4863) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4863)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km4 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km4 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4832) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4991) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4983) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4832)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_4861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4981) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4861)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4861) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4993) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4987) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km4 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4925)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4980) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4992) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4989) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4995) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4984) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4990) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4986) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4997) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4985) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4912) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4912)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4925) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4925)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4150) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4825)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4825) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3005) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4835)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2285) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4830) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4830)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5001 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2371

theorem s_COVER_M8_5002 : FcLB (evalCNF [[2, 11], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5003 : FcLB (evalCNF [[2, 11], [7, 8]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2353

theorem s_COVER_M8_5004 : FcLB (evalCNF [[6], [2, 11], [7, 8]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5003

theorem s_COVER_M8_5005 : FcLB (evalCNF [[2, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_5002 s_COVER_M8_839 s_COVER_M8_5004 s_COVER_M8_4018 s_COVER_M8_4019

theorem s_COVER_M8_5006 : FcLB (evalCNF [[4], [2, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5005

theorem s_COVER_M8_5007 : FcLB (evalCNF [[2, 11], [4, 8], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5005

theorem s_COVER_M8_5008 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5006 s_COVER_M8_5007

theorem s_COVER_M8_5009 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5008

theorem s_COVER_M8_5010 : FcLB (evalCNF [[2, 10], [2, 11], [6, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5011 : FcLB (evalCNF [[7], [2, 10], [2, 11], [6, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5010

theorem s_COVER_M8_5012 : FcLB (evalCNF [[0, 7], [2, 10], [2, 11], [6, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5011 s_COVER_M8_838

theorem s_COVER_M8_5013 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5012 s_COVER_M8_4077

theorem s_COVER_M8_5014 : FcLB (evalCNF [[2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5013

theorem s_COVER_M8_5015 : FcLB (evalCNF [[2, 11], [4, 8], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5014

theorem s_COVER_M8_5016 : FcLB (evalCNF [[1, 9], [6, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5017 : FcLB (evalCNF [[1, 9], [6, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2572

theorem s_COVER_M8_5018 : FcLB (evalCNF [[2], [1, 9], [6, 10]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5017

theorem s_COVER_M8_5019 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_5016 s_COVER_M8_3643 s_COVER_M8_5018 s_COVER_M8_3648 s_COVER_M8_3649

theorem s_COVER_M8_5020 : FcLB (evalCNF [[4], [1, 9], [2, 11], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5019

theorem s_COVER_M8_5021 : FcLB (evalCNF [[1, 9], [2, 11], [4, 9], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5019

theorem s_COVER_M8_5022 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5020 s_COVER_M8_5021

theorem s_COVER_M8_5023 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5022

theorem s_COVER_M8_5024 : FcLB (evalCNF [[2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4081

theorem s_COVER_M8_5025 : FcLB (evalCNF [[2, 11], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5024

theorem s_COVER_M8_5026 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4573

theorem s_COVER_M8_5027 : FcLB (evalCNF [[4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2637

theorem s_COVER_M8_5028 : FcLB (evalCNF [[4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4978

theorem s_COVER_M8_5029 : FcLB (evalCNF [[2, 11], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4082

theorem s_COVER_M8_5030 : FcLB (evalCNF [[7], [2, 10], [2, 11], [6, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1290

theorem s_COVER_M8_5031 : FcLB (evalCNF [[2, 10], [2, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5030 s_COVER_M8_890

theorem s_COVER_M8_5032 : FcLB (evalCNF [[2, 11], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5031 s_COVER_M8_5005

theorem s_COVER_M8_5033 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5032

theorem s_COVER_M8_5034 : FcLB (evalCNF [[1, 9], [4, 8], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5035 : FcLB (evalCNF [[2], [1, 9], [4, 8], [4, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5034

theorem s_COVER_M8_5036 : FcLB (evalCNF [[1, 2], [1, 9], [4, 8], [4, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5037 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [4, 8], [4, 9]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5035 s_COVER_M8_5036

theorem s_COVER_M8_5038 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5037

theorem s_COVER_M8_5039 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5038

theorem s_COVER_M8_5040 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4079 s_COVER_M8_1199

theorem s_COVER_M8_5041 : FcLB (evalCNF [[1, 9], [2, 11], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5042 : FcLB (evalCNF [[1, 9], [2, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1977

theorem s_COVER_M8_5043 : FcLB (evalCNF [[10], [1, 9], [2, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5042

theorem s_COVER_M8_5044 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_5041 s_COVER_M8_3932 s_COVER_M8_5043 s_COVER_M8_3936 s_COVER_M8_3937

theorem s_COVER_M8_5045 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5040 s_COVER_M8_5044

theorem s_COVER_M8_5046 : FcLB (evalCNF [[1, 9], [2, 11], [4, 9], [6, 10], [1, 2, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5045

theorem s_COVER_M8_5047 : FcLB (evalCNF [[2, 11], [4, 8], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5032

theorem s_COVER_M8_5048 : FcLB (evalCNF [[4, 8], [4, 9], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5049 : FcLB (evalCNF [[11], [4, 8], [4, 9], [7, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5048

theorem s_COVER_M8_5050 : FcLB (evalCNF [[4, 8], [4, 9], [7, 8], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5051 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5049 s_COVER_M8_5050

theorem s_COVER_M8_5052 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5051

theorem s_COVER_M8_5053 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5052

theorem s_COVER_M8_5054 : FcLB (evalCNF [[4], [1, 9], [2, 11], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5044

theorem s_COVER_M8_5055 : FcLB (evalCNF [[1, 9], [2, 11], [4, 9], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5044

theorem s_COVER_M8_5056 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5054 s_COVER_M8_5055

theorem s_COVER_M8_5057 : FcLB (evalCNF [[6], [4, 8], [4, 9], [7, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5048

theorem s_COVER_M8_5058 : FcLB (evalCNF [[4, 8], [4, 9], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5059 : FcLB (evalCNF [[4, 8], [4, 9], [6, 7], [6, 10], [7, 8]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5057 s_COVER_M8_5058

theorem s_COVER_M8_5060 : FcLB (evalCNF [[4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5059

theorem s_COVER_M8_5061 : FcLB (evalCNF [[1, 9], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5060

theorem s_COVER_M8_5062 : FcLB (evalCNF [[4, 8], [4, 9], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5063 : FcLB (evalCNF [[1], [4, 8], [4, 9], [7, 8]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5062

theorem s_COVER_M8_5064 : FcLB (evalCNF [[1, 9], [4, 8], [4, 9], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5065 : FcLB (evalCNF [[1, 2], [1, 9], [4, 8], [4, 9], [7, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5063 s_COVER_M8_5064

theorem s_COVER_M8_5066 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5065

theorem s_COVER_M8_5067 : FcLB (evalCNF [[6], [1, 2], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5066

theorem s_COVER_M8_5068 : FcLB (evalCNF [[1, 9], [2, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3998

theorem s_COVER_M8_5069 : FcLB (evalCNF [[10], [1, 9], [2, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5068

theorem s_COVER_M8_5070 : FcLB (evalCNF [[1, 9], [2, 11], [6, 10], [1, 2, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_2563 s_COVER_M8_4395 s_COVER_M8_2568 s_COVER_M8_5069 s_COVER_M8_2573

theorem s_COVER_M8_5071 : FcLB (evalCNF [[7], [1, 9], [2, 11], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5070

theorem s_COVER_M8_5072 : FcLB (evalCNF [[4], [7], [1, 9], [2, 11], [6, 10], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5071

theorem s_COVER_M8_5073 : FcLB (evalCNF [[1, 9], [4, 8], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5074 : FcLB (evalCNF [[7], [1, 9], [4, 8], [4, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5073

theorem s_COVER_M8_5075 : FcLB (evalCNF [[1, 9], [4, 8], [4, 9], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5076 : FcLB (evalCNF [[1, 9], [4, 8], [4, 9], [7, 8], [7, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5074 s_COVER_M8_5075

theorem s_COVER_M8_5077 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5076

theorem s_COVER_M8_5078 : FcLB (evalCNF [[10], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5077

theorem s_COVER_M8_5079 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 9], [7, 8]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5063 s_COVER_M8_5064

theorem s_COVER_M8_5080 : FcLB (evalCNF [[1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5079

theorem s_COVER_M8_5081 : FcLB (evalCNF [[11], [1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5080

theorem s_COVER_M8_5082 : FcLB (evalCNF [[2, 10], [2, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5011 s_COVER_M8_838

theorem s_COVER_M8_5083 : FcLB (evalCNF [[2, 10], [2, 11], [4, 8], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5082

theorem s_COVER_M8_5084 : FcLB (evalCNF [[9], [2, 10], [2, 11], [4, 8], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5083

theorem s_COVER_M8_5085 : FcLB (evalCNF [[6, 10], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2046

theorem s_COVER_M8_5086 : FcLB (evalCNF [[11], [6, 10], [7, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5085

theorem s_COVER_M8_5087 : FcLB (evalCNF [[2, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4719 s_COVER_M8_891 s_COVER_M8_5086 s_COVER_M8_4075 s_COVER_M8_4076

theorem s_COVER_M8_5088 : FcLB (evalCNF [[1], [2, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5087

theorem s_COVER_M8_5089 : FcLB (evalCNF [[1], [4], [2, 11], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5088

theorem s_COVER_M8_5090 : FcLB (evalCNF [[8], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_892

theorem s_COVER_M8_5091 : FcLB (evalCNF [[8], [9], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5090

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5092 : FcLB (evalCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]]) 12 :=
  have hn : isNormCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 1 false = [[9], [2, 10], [2, 11], [4, 8], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 10], [2, 11], [4, 8], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 1 true = [[2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 2 false = [[11], [1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[11], [1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 2 true = [[1, 9], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 4 false = [[8], [9], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [9], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 4 true = [[1, 9], [2, 11], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 11], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 6 false = [[10], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]] := rfl
  have hn0_6 : isNormCNF [[10], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [7, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 6 true = [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [1, 2, 10]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 7 false = [[8], [1, 9], [2, 11], [4, 9], [6, 10], [6, 11], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 9], [2, 11], [4, 9], [6, 10], [6, 11], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 7 true = [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [1, 2, 10]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [1, 2, 10]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 8 false = [[4], [7], [1, 9], [2, 11], [6, 10], [1, 2, 10]] := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 8 true = [[1, 9], [2, 11], [4, 9], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 9 false = [[1], [4], [2, 11], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 11], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 9 true = [[2, 11], [4, 8], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [4, 8], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 10 false = [[6], [1, 2], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [1, 2], [1, 9], [2, 11], [4, 8], [4, 9], [7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 10 true = [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [2, 11], [4, 8], [4, 9], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 11 false = [[2], [1, 9], [4, 8], [4, 9], [6, 7], [6, 10], [7, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [1, 9], [4, 8], [4, 9], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] 11 true = [[1, 9], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5084) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5084) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5008) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5008)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5078) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5039) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5078) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5056) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5056)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5047) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5047)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5084) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5084) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5008) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5008)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5078) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5039) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5078) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5039)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5056) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5056)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5047) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5047)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5081) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5081) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5061) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5061)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5091) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5033) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5033)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5056) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5056)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5047) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5047)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5078) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5078) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5039) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5039)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5056) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5056) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3203) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5056) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5056)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5072) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5046) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5046)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5089) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5047) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5047)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5067) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5053) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5053)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5093 : FcLB (evalCNF [[1, 9], [2, 11], [4, 9], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5040

theorem s_COVER_M8_5094 : FcLB (evalCNF [[8], [1, 9], [2, 11], [4, 9], [6, 10], [6, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5093

theorem s_COVER_M8_5095 : FcLB (evalCNF [[0, 1], [0, 8], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4080

theorem s_COVER_M8_5096 : FcLB (evalCNF [[4], [0, 1], [0, 8], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5095

theorem s_COVER_M8_5097 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5098 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [6, 10], [6, 11], [1, 2, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5099 : FcLB (evalCNF [[8], [2, 11], [6, 10], [6, 11], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3197

theorem s_COVER_M8_5100 : FcLB (evalCNF [[2, 11], [4, 8], [6, 10], [6, 11], [1, 2, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5099

theorem s_COVER_M8_5101 : FcLB (evalCNF [[0, 8], [2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_5094 s_COVER_M8_5096 s_COVER_M8_5097 s_COVER_M8_5098 s_COVER_M8_5100

theorem s_COVER_M8_5102 : FcLB (evalCNF [[0, 9], [4, 8], [4, 9], [6, 7], [6, 10], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3018

theorem s_COVER_M8_5103 : FcLB (evalCNF [[2], [0, 9], [4, 8], [4, 9], [6, 7], [6, 10], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5102

theorem s_COVER_M8_5104 : FcLB (evalCNF [[0, 9], [2, 10], [4, 8], [4, 9], [6, 10], [0, 7, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5105 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [4, 9], [0, 7, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5106 : FcLB (evalCNF [[2], [0, 9], [4, 8], [4, 9], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1497

theorem s_COVER_M8_5107 : FcLB (evalCNF [[0, 9], [2, 10], [4, 8], [4, 9], [0, 7, 8]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5106

theorem s_COVER_M8_5108 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 6) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_5103 s_COVER_M8_4608 s_COVER_M8_5104 s_COVER_M8_5105 s_COVER_M8_5107

theorem s_COVER_M8_5109 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3940 s_COVER_M8_5013

theorem s_COVER_M8_5110 : FcLB (evalCNF [[4], [0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5109

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5111 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 0 false = [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 0 true = [[2, 11], [4, 8], [4, 9], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 11], [4, 8], [4, 9], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 1 false = [[0, 9], [2, 10], [2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hr1_1 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 1 true = [[2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hr0_2 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 2 false = [[11], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[11], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 2 true = [[4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 4 false = [[8], [9], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [9], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 4 true = [[2, 11], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 11], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 6 false = [[10], [2, 11], [4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [2, 11], [4, 8], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 6 true = [[2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_6 : isNormCNF [[2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  have hr0_7 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 7 false = [[0, 8], [2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [2, 11], [4, 8], [4, 9], [6, 10], [6, 11], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_7 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 7 true = [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn1_7 : isNormCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr0_8 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 8 false = [[4], [0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 8 true = [[2, 11], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 11], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 9 false = [[4], [0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [2, 11], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 9 true = [[2, 11], [4, 8], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [4, 8], [6, 10], [0, 7, 8], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 10 false = [[6], [1, 2], [2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [1, 2], [2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_10 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 10 true = [[2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[2, 11], [4, 8], [4, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 11 false = [[2], [4, 8], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[2], [4, 8], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]] 11 true = [[4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km4 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5029) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5029)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5001) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5023)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5015)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5092) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5028)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5108) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5009) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5009)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5027) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5027)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5001) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5001)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5023) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5023)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5015) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5015)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5028) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2638) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5028)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5001) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5001)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5001) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5001) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4574) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5001) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5001)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5023) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5023)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5101) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5023) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5023)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5025) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5025)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4083) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5015) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5015)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2372) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5026) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5026)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5112 : FcLB (evalCNF [[6, 10], [7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5032

theorem s_COVER_M8_5113 : FcLB (evalCNF [[6, 10], [7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1334 s_COVER_M8_5112

theorem s_COVER_M8_5114 : FcLB (evalCNF [[6, 10], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5113

theorem s_COVER_M8_5115 : FcLB (evalCNF [[4, 9], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3112

theorem s_COVER_M8_5116 : FcLB (evalCNF [[3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3555

theorem s_COVER_M8_5117 : FcLB (evalCNF [[3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4644 s_COVER_M8_5116

theorem s_COVER_M8_5118 : FcLB (evalCNF [[4, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5117

theorem s_COVER_M8_5119 : FcLB (evalCNF [[2, 11], [6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5109

theorem s_COVER_M8_5120 : FcLB (evalCNF [[6, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5119

theorem s_COVER_M8_5121 : FcLB (evalCNF [[0, 7], [3, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5122 : FcLB (evalCNF [[7], [3, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1892

theorem s_COVER_M8_5123 : FcLB (evalCNF [[0, 7], [3, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5122

theorem s_COVER_M8_5124 : FcLB (evalCNF [[6], [0, 7], [3, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5123

theorem s_COVER_M8_5125 : FcLB (evalCNF [[0, 7], [3, 11], [6, 10], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_5121 s_COVER_M8_3624 s_COVER_M8_5124 s_COVER_M8_3629 s_COVER_M8_3630

theorem s_COVER_M8_5126 : FcLB (evalCNF [[4], [0, 7], [3, 11], [6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5125

theorem s_COVER_M8_5127 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5125

theorem s_COVER_M8_5128 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [4, 9], [6, 10], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5126 s_COVER_M8_5127

theorem s_COVER_M8_5129 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5128

theorem s_COVER_M8_5130 : FcLB (evalCNF [[4], [2, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5087

theorem s_COVER_M8_5131 : FcLB (evalCNF [[2, 11], [4, 8], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5087

theorem s_COVER_M8_5132 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [7, 8], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5130 s_COVER_M8_5131

theorem s_COVER_M8_5133 : FcLB (evalCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5132

theorem s_COVER_M8_5134 : FcLB (evalCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2960

theorem s_COVER_M8_5135 : FcLB (evalCNF [[0, 8], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3139

theorem s_COVER_M8_5136 : FcLB (evalCNF [[2, 3], [4, 9], [0, 7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1491

theorem s_COVER_M8_5137 : FcLB (evalCNF [[4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5136

theorem s_COVER_M8_5138 : FcLB (evalCNF [[7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_945

theorem s_COVER_M8_5139 : FcLB (evalCNF [[4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5138

theorem s_COVER_M8_5140 : FcLB (evalCNF [[10], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5139

theorem s_COVER_M8_5141 : FcLB (evalCNF [[6, 7], [6, 10], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5142 : FcLB (evalCNF [[4], [6, 7], [6, 10], [7, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5141

theorem s_COVER_M8_5143 : FcLB (evalCNF [[4, 8], [6, 7], [6, 10], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5144 : FcLB (evalCNF [[4, 8], [4, 9], [6, 7], [6, 10], [7, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5142 s_COVER_M8_5143

theorem s_COVER_M8_5145 : FcLB (evalCNF [[4, 9], [6, 7], [6, 10], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5144

theorem s_COVER_M8_5146 : FcLB (evalCNF [[4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5145

theorem s_COVER_M8_5147 : FcLB (evalCNF [[4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5146

theorem s_COVER_M8_5148 : FcLB (evalCNF [[4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4828

theorem s_COVER_M8_5149 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5150 : FcLB (evalCNF [[6], [3, 4], [3, 11], [4, 9]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5149

theorem s_COVER_M8_5151 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_5152 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9], [6, 10], [6, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5150 s_COVER_M8_5151

theorem s_COVER_M8_5153 : FcLB (evalCNF [[3, 4], [3, 11], [4, 9], [6, 10], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5152

theorem s_COVER_M8_5154 : FcLB (evalCNF [[3, 11], [4, 9], [6, 10], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5153

theorem s_COVER_M8_5155 : FcLB (evalCNF [[4, 9], [6, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5154

theorem s_COVER_M8_5156 : FcLB (evalCNF [[6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4930

theorem s_COVER_M8_5157 : FcLB (evalCNF [[3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_209

theorem s_COVER_M8_5158 : FcLB (evalCNF [[3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5157

theorem s_COVER_M8_5159 : FcLB (evalCNF [[9], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5158

theorem s_COVER_M8_5160 : FcLB (evalCNF [[3, 11], [6, 10], [0, 7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4809

theorem s_COVER_M8_5161 : FcLB (evalCNF [[6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5160

theorem s_COVER_M8_5162 : FcLB (evalCNF [[4], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5161

theorem s_COVER_M8_5163 : FcLB (evalCNF [[4, 9], [7, 8], [2, 3, 11], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4965

theorem s_COVER_M8_5164 : FcLB (evalCNF [[4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5163

theorem s_COVER_M8_5165 : FcLB (evalCNF [[6], [4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5164

theorem s_COVER_M8_5166 : FcLB (evalCNF [[3, 11], [4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4930

theorem s_COVER_M8_5167 : FcLB (evalCNF [[4, 9], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4952

theorem s_COVER_M8_5168 : FcLB (evalCNF [[4, 9], [6, 10], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5167

theorem s_COVER_M8_5169 : FcLB (evalCNF [[6, 10], [7, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5087

theorem s_COVER_M8_5170 : FcLB (evalCNF [[6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5169

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5171 : FcLB (evalCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 13 :=
  have hn : isNormCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 0 false = [[4, 9], [6, 10], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[4, 9], [6, 10], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 0 true = [[4, 9], [6, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[4, 9], [6, 10], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 2 false = [[3, 11], [4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[3, 11], [4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 2 true = [[4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 3 false = [[2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[2, 11], [4, 8], [4, 9], [6, 10], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 3 true = [[4, 9], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[4, 9], [6, 10], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 4 false = [[9], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[9], [3, 8], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 4 true = [[6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 6 false = [[10], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [4, 9], [7, 11], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 6 true = [[4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 7 false = [[0, 8], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [4, 9], [6, 10], [6, 11], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 7 true = [[4, 9], [6, 10], [2, 3, 11], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[4, 9], [6, 10], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 8 false = [[0, 7], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 8 true = [[4, 9], [6, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[4, 9], [6, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 9 false = [[4], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [6, 10], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 9 true = [[6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 10 false = [[6], [4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 10 true = [[4, 9], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] := rfl
  have hr0_11 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 11 false = [[2, 3], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_11 : isNormCNF [[2, 3], [4, 9], [6, 7], [6, 10], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[4, 9], [6, 10], [0, 7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]] 11 true = [[4, 9], [6, 10], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[4, 9], [6, 10], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5147)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5155) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5155) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5155) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5168) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5155)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km4 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5147)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5147) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5135) (fg_km3 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5133) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km6 hn hn1_4 hr1_4 hr1_6 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5137 rfl (le_of_ble rfl) s_COVER_M8_5140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5135) (fg_km4 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156) (fg_km5 hn hn0_9 hr1_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5170 rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km2_d1 hn hr1_9 rfl (le_of_ble rfl) s_COVER_M8_5156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5159) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5135) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km5 hn hn0_10 hr1_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5137 rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km2_d1 hn hr1_10 rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5140) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5135) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5135) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5162) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5134) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5156)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5165) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5148) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5148)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5172 : FcLB (evalCNF [[0, 7], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4945

theorem s_COVER_M8_5173 : FcLB (evalCNF [[0, 7], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5172

theorem s_COVER_M8_5174 : FcLB (evalCNF [[0, 7], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5173

theorem s_COVER_M8_5175 : FcLB (evalCNF [[0, 7], [2, 10], [2, 11], [6, 10], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5030 s_COVER_M8_890

theorem s_COVER_M8_5176 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5175 s_COVER_M8_4020

theorem s_COVER_M8_5177 : FcLB (evalCNF [[0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_3652 s_COVER_M8_5176

theorem s_COVER_M8_5178 : FcLB (evalCNF [[0, 7], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5177

theorem s_COVER_M8_5179 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]]) 8 :=
  have hn : isNormCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 false = [[7], [9], [3, 4], [3, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [3, 4], [3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 0 true = [[3, 4], [3, 11], [4, 9], [7, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [3, 11], [4, 9], [7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 false = [[4], [11], [0, 7], [0, 9]] := rfl
  have hn0_3 : isNormCNF [[4], [11], [0, 7], [0, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 3 true = [[0, 7], [0, 9], [4, 9], [7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [0, 9], [4, 9], [7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 false = [[3], [9], [0, 7], [7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 4 true = [[0, 7], [0, 9], [3, 11], [7, 11]] := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 false = [[0], [11], [3, 4], [4, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [11], [3, 4], [4, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 7 true = [[0, 9], [3, 4], [3, 11], [4, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [3, 4], [3, 11], [4, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 false = [[0], [4], [3, 11], [7, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [4], [3, 11], [7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 9 true = [[0, 7], [3, 4], [3, 11], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [3, 11], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 false = [[3], [7], [0, 9], [4, 9]] := rfl
  have hn0_11 : isNormCNF [[3], [7], [0, 9], [4, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [0, 9], [3, 4], [3, 11], [4, 9], [7, 11]] 11 true = [[0, 7], [0, 9], [3, 4], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [0, 9], [3, 4], [4, 9]] = true := rfl
  cnf_first_gate (vs := [0, 3, 4, 7, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4208 rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4196)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4208 rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4196)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4208 rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4196) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4196)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4199 rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4195)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4275 rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4195) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4205 rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4194) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4194)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4202 rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4275 rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3743) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2585)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5180 : FcLB (evalCNF [[0, 7], [3, 4], [3, 11], [4, 9], [7, 11], [0, 1, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5179

theorem s_COVER_M8_5181 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5180

theorem s_COVER_M8_5182 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5181

theorem s_COVER_M8_5183 : FcLB (evalCNF [[3, 4], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2186

theorem s_COVER_M8_5184 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5183

theorem s_COVER_M8_5185 : FcLB (evalCNF [[2, 10], [6, 10], [2, 3, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5010

theorem s_COVER_M8_5186 : FcLB (evalCNF [[2, 10], [6, 10], [2, 3, 11], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1123 s_COVER_M8_5185

theorem s_COVER_M8_5187 : FcLB (evalCNF [[4], [2, 10], [6, 10], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5186

theorem s_COVER_M8_5188 : FcLB (evalCNF [[2, 10], [6, 10], [6, 7, 11]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_874

theorem s_COVER_M8_5189 : FcLB (evalCNF [[2, 10], [6, 10], [2, 3, 11], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_890 s_COVER_M8_5188

theorem s_COVER_M8_5190 : FcLB (evalCNF [[2, 10], [3, 4], [6, 10], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5189

theorem s_COVER_M8_5191 : FcLB (evalCNF [[2, 10], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5187 s_COVER_M8_5190

theorem s_COVER_M8_5192 : FcLB (evalCNF [[3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5191

theorem s_COVER_M8_5193 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [4, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1412 rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1407) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1415 rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1417 rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1431) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1416 rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1405) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_464)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_5194 : FcLB (evalCNF [[1, 2], [1, 9], [3, 4], [4, 9], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5193

theorem s_COVER_M8_5195 : FcLB (evalCNF [[1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5194

theorem s_COVER_M8_5196 : FcLB (evalCNF [[3, 4], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5195

theorem s_COVER_M8_5197 : FcLB (evalCNF [[3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5196

theorem s_COVER_M8_5198 : FcLB (evalCNF [[0, 7], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5176

theorem s_COVER_M8_5199 : FcLB (evalCNF [[0, 7], [3, 4], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5198

theorem s_COVER_M8_5200 : FcLB (evalCNF [[10], [0, 7], [3, 4], [3, 11], [4, 9], [7, 11], [0, 1, 9]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5180

theorem s_COVER_M8_5201 : FcLB (evalCNF [[0, 7], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5200 s_COVER_M8_4874

theorem s_COVER_M8_5202 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]]) 7 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 false = [[2], [9], [3, 4]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 4]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 1 true = [[2, 3], [3, 4], [4, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 4], [4, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 false = [[1], [3], [4, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [4, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 2 true = [[1, 9], [3, 4], [4, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 4], [4, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 false = [[2], [4], [1, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [4], [1, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 3 true = [[1, 2], [1, 9], [4, 9]] := rfl
  have hr0_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 false = [[3], [9], [1, 2]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [1, 2]] = true := rfl
  have hr1_4 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 4 true = [[1, 2], [1, 9], [2, 3]] := rfl
  have hn1_4 : isNormCNF [[1, 2], [1, 9], [2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 false = [[1], [4], [2, 3]] := rfl
  have hn0_9 : isNormCNF [[1], [4], [2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 4], [4, 9]] 9 true = [[1, 2], [2, 3], [3, 4]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 4]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1990 rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1432)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1988 rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1406) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1978 rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1408)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1975 rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1537) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_430)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_5203 : FcLB (evalCNF [[1, 9], [2, 3], [3, 4], [4, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5202

theorem s_COVER_M8_5204 : FcLB (evalCNF [[1, 9], [3, 4], [4, 9], [1, 2, 10], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5203

theorem s_COVER_M8_5205 : FcLB (evalCNF [[1, 9], [3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5204

theorem s_COVER_M8_5206 : FcLB (evalCNF [[7], [1, 9], [3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5205

theorem s_COVER_M8_5207 : FcLB (evalCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 false = [[1], [7], [6, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [7], [6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 0 true = [[1, 10], [6, 7], [6, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 false = [[0], [10], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [10], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 1 true = [[0, 7], [6, 7], [6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 7], [6, 7], [6, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 false = [[7], [10], [0, 1]] := rfl
  have hn0_6 : isNormCNF [[7], [10], [0, 1]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 6 true = [[0, 1], [0, 7], [1, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 7], [1, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 false = [[0], [6], [1, 10]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [1, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 7 true = [[0, 1], [1, 10], [6, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 10], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 false = [[1], [6], [0, 7]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [0, 7]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 7], [1, 10], [6, 7], [6, 10]] 10 true = [[0, 1], [0, 7], [6, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 7], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4770 rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4770 rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4770 rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4770 rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4118) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4118)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2554 rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2551)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4769 rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2553 rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2592) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4769 rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2552)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2553 rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2551) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2553 rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2552) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1564)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_5208 : FcLB (evalCNF [[0, 1], [0, 7], [6, 7], [6, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5207

theorem s_COVER_M8_5209 : FcLB (evalCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5208

theorem s_COVER_M8_5210 : FcLB (evalCNF [[0, 1], [0, 7], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4078 s_COVER_M8_5209

theorem s_COVER_M8_5211 : FcLB (evalCNF [[4], [0, 1], [0, 7], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5210

theorem s_COVER_M8_5212 : FcLB (evalCNF [[7], [1, 9], [3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5205

theorem s_COVER_M8_5213 : FcLB (evalCNF [[6], [2, 3], [2, 10], [3, 4], [4, 9]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2853

theorem s_COVER_M8_5214 : FcLB (evalCNF [[0], [6], [2, 3], [2, 10], [3, 4], [4, 9]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5213

theorem s_COVER_M8_5215 : FcLB (evalCNF [[2], [0, 7], [0, 9], [6, 7], [6, 10]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2580

theorem s_COVER_M8_5216 : FcLB (evalCNF [[2], [4], [0, 7], [0, 9], [6, 7], [6, 10]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5215

theorem s_COVER_M8_5217 : FcLB (evalCNF [[0, 7], [0, 9], [2, 3], [2, 10], [3, 4], [4, 9], [6, 7], [6, 10]]) 11 :=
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
  cnf_first_gate (vs := [0, 2, 3, 4, 6, 7, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2667 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5216 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2667 rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2877)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2877) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5216 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2665 rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2885)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2885) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5216 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5216 rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2605) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2605)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2890 rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2874) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2628 rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2870)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5214 rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2610) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2610)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3046 rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2880) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2888) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2888)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5218 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5217

theorem s_COVER_M8_5219 : FcLB (evalCNF [[0, 7], [0, 9], [3, 4], [4, 9], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4619

theorem s_COVER_M8_5220 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5219

theorem s_COVER_M8_5221 : FcLB (evalCNF [[10], [0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5220

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5222 : FcLB (evalCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 0 false = [[7], [1, 9], [3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[7], [1, 9], [3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 0 true = [[3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[3, 4], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 1 false = [[0, 7], [0, 9], [2, 10], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hr1_1 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 1 true = [[0, 7], [3, 4], [4, 9], [6, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 2 false = [[0, 7], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[0, 7], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 2 true = [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 3 false = [[4], [0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[4], [0, 7], [2, 11], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 3 true = [[0, 7], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 7], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 4 false = [[3], [9], [0, 7], [6, 10], [1, 2, 10], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[3], [9], [0, 7], [6, 10], [1, 2, 10], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 4 true = [[0, 7], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 7], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 6 false = [[10], [0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 7], [3, 4], [4, 9], [7, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 6 true = [[0, 7], [3, 4], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [3, 4], [4, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 7 false = [[0], [3, 4], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_7 : isNormCNF [[0], [3, 4], [4, 9], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 7 true = [[3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 9 false = [[4], [0, 1], [0, 7], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [0, 7], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 9 true = [[0, 7], [3, 4], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [3, 4], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 10 false = [[6], [0, 7], [1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 7], [1, 2], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 10 true = [[0, 7], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 7], [3, 4], [4, 9], [0, 1, 9], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 11 false = [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 7], [2, 3], [3, 4], [4, 9], [6, 7], [6, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11], [6, 7, 11]] 11 true = [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 7], [3, 4], [4, 9], [6, 10], [0, 1, 9], [1, 2, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 7, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5192) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5192) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5192)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5192) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5192)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5192) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5212) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5192) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5192)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5218) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5129) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5129)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km3 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5201)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5178) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5174) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5197) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5110) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5174)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5197) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5178) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5178)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5221) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5184) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5184)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5182)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_3186) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5197)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5211) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5199) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5199)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2892) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5182)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5223 : FcLB (evalCNF [[1, 10], [3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5116

theorem s_COVER_M8_5224 : FcLB (evalCNF [[3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4952

theorem s_COVER_M8_5225 : FcLB (evalCNF [[3, 11], [6, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2060

theorem s_COVER_M8_5226 : FcLB (evalCNF [[7], [3, 11], [6, 10]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5225

theorem s_COVER_M8_5227 : FcLB (evalCNF [[3, 11], [6, 10], [7, 8], [6, 7, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_4719 s_COVER_M8_4718 s_COVER_M8_5086 s_COVER_M8_5226 s_COVER_M8_4076

theorem s_COVER_M8_5228 : FcLB (evalCNF [[4], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5227

theorem s_COVER_M8_5229 : FcLB (evalCNF [[1], [4], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5228

theorem s_COVER_M8_5230 : FcLB (evalCNF [[6], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4652

theorem s_COVER_M8_5231 : FcLB (evalCNF [[1], [6], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5230

theorem s_COVER_M8_5232 : FcLB (evalCNF [[9], [3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1885

theorem s_COVER_M8_5233 : FcLB (evalCNF [[9], [10], [3, 11], [7, 8], [3, 4, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5232

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5234 : FcLB (evalCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 12 :=
  have hn : isNormCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 1 false = [[9], [10], [3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[9], [10], [3, 11], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 1 true = [[3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 3 false = [[11], [1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[11], [1, 9], [1, 10], [4, 8], [4, 9], [6, 10], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 3 true = [[1, 9], [1, 10], [4, 9], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [1, 10], [4, 9], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 4 false = [[9], [1, 10], [3, 8], [3, 11], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[9], [1, 10], [3, 8], [3, 11], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 4 true = [[1, 9], [1, 10], [3, 11], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [1, 10], [3, 11], [6, 10], [7, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 6 false = [[10], [1, 9], [3, 11], [4, 9], [7, 8], [7, 11], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [1, 9], [3, 11], [4, 9], [7, 8], [7, 11], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 6 true = [[1, 9], [1, 10], [3, 11], [4, 9], [7, 8], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [1, 10], [3, 11], [4, 9], [7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 7 false = [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 7 true = [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 8 false = [[7], [1, 9], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 9], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 8 true = [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 9 false = [[1], [4], [3, 11], [6, 10], [7, 8], [6, 7, 11]] := rfl
  have hr1_9 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 9 true = [[1, 10], [3, 11], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hr0_10 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 10 false = [[1], [6], [3, 11], [4, 9], [7, 8], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [3, 11], [4, 9], [7, 8], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 10 true = [[1, 9], [3, 11], [4, 9], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 9], [3, 11], [4, 9], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 11 false = [[3], [1, 9], [1, 10], [4, 9], [6, 7], [6, 10], [7, 8]] := rfl
  have hn0_11 : isNormCNF [[3], [1, 9], [1, 10], [4, 9], [6, 7], [6, 10], [7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] 11 true = [[1, 9], [1, 10], [4, 9], [6, 10], [7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [1, 10], [4, 9], [6, 10], [7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5233) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5224) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5224)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4666)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4969) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4866) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4969) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4866)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4711) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4962) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4959) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4962) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4959)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4953) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4953)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4717) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4703) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4717) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4703)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4666) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4666) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4666) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4666)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4666) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4753) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4666) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4666)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4711) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4962) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4959) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4962) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4959)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4953) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4969) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4969) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4866) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4866)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4711) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4711)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4711) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4739) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4711) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4711)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4953) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4953)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4962) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4962) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4959) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4959)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5229) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4954) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4954)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5231) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4953) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4953)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_5235 : FcLB (evalCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 0 false = [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [1, 10], [3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_0 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 0 true = [[1, 10], [3, 11], [4, 9], [6, 10], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 1 false = [[10], [0, 9], [3, 11], [4, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 9], [3, 11], [4, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 1 true = [[3, 11], [4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 11], [4, 9], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 3 false = [[11], [1, 10], [4, 8], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8]] := rfl
  have hr1_3 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 3 true = [[1, 10], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hr0_4 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 4 false = [[9], [1, 10], [3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_4 : isNormCNF [[9], [1, 10], [3, 8], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 4 true = [[1, 10], [3, 11], [6, 10], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [3, 11], [6, 10], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 6 false = [[10], [3, 11], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [3, 11], [4, 9], [7, 11], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 6 true = [[1, 10], [3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 7 false = [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 10], [3, 11], [4, 9], [6, 10], [6, 11], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 7 true = [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [3, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 8 false = [[0, 7], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 7], [1, 10], [3, 4], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 8 true = [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 9 false = [[4], [0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[4], [0, 1], [1, 10], [3, 11], [6, 10], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 9 true = [[1, 10], [3, 11], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 10], [3, 11], [6, 10], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 10 false = [[1], [6], [3, 11], [4, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn0_10 : isNormCNF [[1], [6], [3, 11], [4, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 10 true = [[3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] := rfl
  have hn1_10 : isNormCNF [[3, 11], [4, 9], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 11 false = [[3], [1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[3], [1, 10], [4, 9], [6, 7], [6, 10], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 10], [3, 11], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8], [6, 7, 11]] 11 true = [[1, 10], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 10], [4, 9], [6, 10], [0, 1, 9], [0, 7, 8], [3, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_5166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km3 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5234)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km3 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5234) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_5166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4975) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5166) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5166)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4979) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4948) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4948)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_778) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4929) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4929)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_4949) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_5223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_4949) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4949) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5223) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_5201)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_3184) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km4 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km4 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_5117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5201) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4135) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4931) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4931)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_2646) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_4932) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5117) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_5117)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_5236 : FcLB (evalCNF [[1, 9], [6, 10], [7, 8], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5112

theorem s_COVER_M8_5237 : FcLB (evalCNF [[1, 9], [2, 3], [4, 9], [1, 2, 10], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2503

theorem s_COVER_M8_5238 : FcLB (evalCNF [[1, 9], [4, 9], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5237

theorem s_COVER_M8_5239 : FcLB (evalCNF [[1, 9], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11], [3, 4, 8]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5238

theorem s_COVER_M8_5240 : FcLB (evalCNF [[1, 9], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5045

theorem s_COVER_M8_5241 : FcLB (evalCNF [[1, 9], [4, 9], [6, 10], [1, 2, 10], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5240

theorem s_COVER_M8_5242 : FcLB (evalCNF [[1, 9], [4, 9], [7, 8], [2, 3, 11], [3, 4, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5167

theorem s_COVER_M8_5243 : FcLB (evalCNF [[3, 11], [4, 9], [6, 10], [7, 8], [3, 4, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4695

theorem s_COVER_M8_5244 : FcLB (evalCNF [[4, 9], [7, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_2031

theorem s_COVER_M8_5245 : FcLB (evalCNF [[3], [4, 9], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5244

theorem s_COVER_M8_5246 : FcLB (evalCNF [[3, 11], [4, 9], [7, 8], [3, 4, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_3124 s_COVER_M8_2949 s_COVER_M8_3126 s_COVER_M8_5245 s_COVER_M8_1490

theorem s_COVER_M8_5247 : FcLB (evalCNF [[6], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5246

theorem s_COVER_M8_5248 : FcLB (evalCNF [[1], [6], [3, 11], [4, 9], [7, 8], [3, 4, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5247

theorem s_COVER_M8_5249 : FcLB (evalCNF [[4], [3, 11], [6, 10], [7, 8], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_4663

end FcKernel.Certs
