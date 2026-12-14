import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5_c0
import FcKernel.Certs.COVER_W5_c1
import FcKernel.Certs.COVER_W5_c2
import FcKernel.Certs.COVER_W5_c3
import FcKernel.Certs.COVER_W5_c4

namespace FcKernel.Certs

theorem s_COVER_W5_1250 : FcLB (evalCNF [[7], [3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1036

theorem s_COVER_W5_1251 : FcLB (evalCNF [[7], [3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1036

theorem s_COVER_W5_1252 : FcLB (evalCNF [[5], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1248

theorem s_COVER_W5_1253 : FcLB (evalCNF [[5], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1248

set_option maxHeartbeats 4000000 in
theorem s_COVER_W5_1254 : FcLB (evalCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]]) 13 :=
  have hn : isNormCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 0 false = [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 0 true = [[5, 7], [1, 2, 3], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[5, 7], [1, 2, 3], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 1 false = [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr1_1 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 1 true = [[5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 2 false = [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] := rfl
  have hr1_2 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 2 true = [[5, 7], [0, 1, 9], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[5, 7], [0, 1, 9], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 3 false = [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [4, 5], [5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr1_3 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 3 true = [[5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_3 : isNormCNF [[5, 7], [0, 1, 9], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_4 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 4 false = [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 4 true = [[5, 7], [0, 1, 9], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[5, 7], [0, 1, 9], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 5 false = [[7], [3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 5 true = [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 9], [1, 2, 3], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 7 false = [[5], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[5], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 7 true = [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 8 false = [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 8 true = [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 9 false = [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [0, 1, 9], [1, 2, 3], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 9 true = [[5, 7], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km3 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1247) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1246) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1035)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km4 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km4 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1250) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1246) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1239)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1239) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1250) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1246) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km3 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1035)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1251) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1246) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_889)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_889) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1250) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1249) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1246) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1219) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1250) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1250) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_843) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1250) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_843)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1252) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1037) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1253) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1037)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1246) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1084)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1255 : FcLB (evalCNF [[8], [4, 5]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_409

theorem s_COVER_W5_1256 : FcLB (evalCNF [[4, 5], [7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1255

theorem s_COVER_W5_1257 : FcLB (evalCNF [[4, 5], [4, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1258 : FcLB (evalCNF [[4, 5], [4, 6, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1257

theorem s_COVER_W5_1259 : FcLB (evalCNF [[4, 5], [5, 6, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_283

theorem s_COVER_W5_1260 : FcLB (evalCNF [[4, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1261 : FcLB (evalCNF [[7, 8], [4, 6, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1260

theorem s_COVER_W5_1262 : FcLB (evalCNF [[4, 5], [4, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1263 : FcLB (evalCNF [[7], [4, 5], [4, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1262

theorem s_COVER_W5_1264 : FcLB (evalCNF [[8], [4, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_283

theorem s_COVER_W5_1265 : FcLB (evalCNF [[6, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1266 : FcLB (evalCNF [[4], [6, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1265

theorem s_COVER_W5_1267 : FcLB (evalCNF [[4, 5], [4, 8], [5, 7], [7, 8]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1268 : FcLB (evalCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]]) 6 :=
  have hn : isNormCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 4 false = [[5], [6, 8], [7, 8]] := rfl
  have hn0_4 : isNormCNF [[5], [6, 8], [7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 4 true = [[7, 8], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[7, 8], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 5 false = [[4], [6, 7], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6, 7], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 5 true = [[7, 8], [4, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[7, 8], [4, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 6 false = [[4, 5], [4, 8], [5, 7], [7, 8]] := rfl
  have hn0_6 : isNormCNF [[4, 5], [4, 8], [5, 7], [7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 6 true = [[4, 5], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 7 false = [[8], [4, 5], [5, 6]] := rfl
  have hr1_7 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 7 true = [[4, 5], [4, 6, 8]] := rfl
  have hr0_8 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 8 false = [[7], [4, 5], [4, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [4, 5], [4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 8 true = [[4, 5], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1266) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1261) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1266) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1267) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1256) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1267) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1256)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1263) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1263) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1266) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1266) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1261) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1261)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1263) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1263) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1263) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1263) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1264) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1269 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_166

theorem s_COVER_W5_1270 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_584

theorem s_COVER_W5_1271 : FcLB (evalCNF [[6], [8]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_300

theorem s_COVER_W5_1272 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_W5_1273 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1272

theorem s_COVER_W5_1274 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 false = [[7], [8]] := rfl
  have hn0_6 : isNormCNF [[7], [8]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 true = [[7, 8]] := rfl
  have hn1_6 : isNormCNF [[7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 false = [[6], [8]] := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 true = [[6, 8]] := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 false = [[6], [7]] := rfl
  have hn0_8 : isNormCNF [[6], [7]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 true = [[6, 7]] := rfl
  have hn1_8 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1271) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1269) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1271) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1269)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1273) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1273) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1270) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1270)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1271) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1271) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1269) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1269)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_1275 : FcLB (evalCNF [[6, 7], [7, 8], [4, 6, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1274

theorem s_COVER_W5_1276 : FcLB (evalCNF [[7, 8], [4, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1275

theorem s_COVER_W5_1277 : FcLB (evalCNF [[7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1268 s_COVER_W5_1276

theorem s_COVER_W5_1278 : FcLB (evalCNF [[7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1277

theorem s_COVER_W5_1279 : FcLB (evalCNF [[3, 4, 5], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1278

theorem s_COVER_W5_1280 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [0, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1281 : FcLB (evalCNF [[0, 1], [0, 4], [1, 3]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1282 : FcLB (evalCNF [[0, 1], [1, 3], [0, 4, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1281

theorem s_COVER_W5_1283 : FcLB (evalCNF [[0, 1], [1, 3], [0, 4, 8], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1280 s_COVER_W5_1282

theorem s_COVER_W5_1284 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4, 5], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1283

theorem s_COVER_W5_1285 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]]) 8 :=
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
  have hr0_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 false = [[5], [8], [0, 1], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 true = [[0, 1], [0, 8], [1, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 false = [[0], [7], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[0], [7], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 true = [[0, 1], [1, 3], [3, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1286 : FcLB (evalCNF [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1285

theorem s_COVER_W5_1287 : FcLB (evalCNF [[6, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_166

theorem s_COVER_W5_1288 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_89

theorem s_COVER_W5_1289 : FcLB (evalCNF [[6], [7]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_300

theorem s_COVER_W5_1290 : FcLB (evalCNF [[7], [8]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_92

theorem s_COVER_W5_1291 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 false = [[7], [8]] := rfl
  have hn0_6 : isNormCNF [[7], [8]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 true = [[7, 8]] := rfl
  have hn1_6 : isNormCNF [[7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 false = [[6], [8]] := rfl
  have hn0_7 : isNormCNF [[6], [8]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 true = [[6, 8]] := rfl
  have hn1_7 : isNormCNF [[6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 false = [[6], [7]] := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 true = [[6, 7]] := rfl
  cnf_first_gate (vs := [6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1290) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1290) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1288) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1288)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1289) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1287) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1289) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1287)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1289) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1287) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1289) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1287)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_1292 : FcLB (evalCNF [[6, 8], [7, 8], [5, 6, 7]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1291

theorem s_COVER_W5_1293 : FcLB (evalCNF [[7, 8], [4, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1292

theorem s_COVER_W5_1294 : FcLB (evalCNF [[7, 8], [5, 6, 7], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1293

theorem s_COVER_W5_1295 : FcLB (evalCNF [[0, 1], [7, 8], [5, 6, 7], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1294

theorem s_COVER_W5_1296 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [0, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1297 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1296

theorem s_COVER_W5_1298 : FcLB (evalCNF [[6, 7], [7, 8], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1275

theorem s_COVER_W5_1299 : FcLB (evalCNF [[0, 1], [6, 7], [7, 8], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1298

theorem s_COVER_W5_1300 : FcLB (evalCNF [[6], [0, 1], [1, 3], [3, 4]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_417

theorem s_COVER_W5_1301 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [6, 7]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1300

theorem s_COVER_W5_1302 : FcLB (evalCNF [[6, 7], [7, 8], [0, 6, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1274

theorem s_COVER_W5_1303 : FcLB (evalCNF [[6, 7], [7, 8], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1302

theorem s_COVER_W5_1304 : FcLB (evalCNF [[3, 4], [6, 7], [7, 8], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1303

theorem s_COVER_W5_1305 : FcLB (evalCNF [[8], [0, 1], [1, 3], [3, 4]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_417

theorem s_COVER_W5_1306 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [7, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1305

theorem s_COVER_W5_1307 : FcLB (evalCNF [[6, 8]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_89

theorem s_COVER_W5_1308 : FcLB (evalCNF [[6, 7]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_584

theorem s_COVER_W5_1309 : FcLB (evalCNF [[6], [8]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_92

theorem s_COVER_W5_1310 : FcLB (evalCNF [[6], [7]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1272

theorem s_COVER_W5_1311 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 false = [[7], [8]] := rfl
  have hn0_6 : isNormCNF [[7], [8]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 true = [[7, 8]] := rfl
  have hn1_6 : isNormCNF [[7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 false = [[6], [8]] := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 true = [[6, 8]] := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 false = [[6], [7]] := rfl
  have hn0_8 : isNormCNF [[6], [7]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 true = [[6, 7]] := rfl
  have hn1_8 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1309) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1307) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1309) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1307)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1310) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1308) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1310) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1308)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1309) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1309) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1307) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1307)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_1312 : FcLB (evalCNF [[6, 7], [7, 8], [4, 6, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1311

theorem s_COVER_W5_1313 : FcLB (evalCNF [[3, 4], [6, 7], [7, 8], [4, 6, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1312

theorem s_COVER_W5_1314 : FcLB (evalCNF [[1], [3, 4], [6, 7], [7, 8], [4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1313

theorem s_COVER_W5_1315 : FcLB (evalCNF [[6, 7], [7, 8], [0, 6, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1311

theorem s_COVER_W5_1316 : FcLB (evalCNF [[0, 1], [6, 7], [7, 8], [0, 6, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1315

theorem s_COVER_W5_1317 : FcLB (evalCNF [[3], [0, 1], [6, 7], [7, 8], [0, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1316

theorem s_COVER_W5_1318 : FcLB (evalCNF [[6], [8], [0, 1], [1, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1305

theorem s_COVER_W5_1319 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [0, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1320 : FcLB (evalCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1319

theorem s_COVER_W5_1321 : FcLB (evalCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1280

theorem s_COVER_W5_1322 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 0 false = [[1], [3, 4], [6, 7], [7, 8], [4, 6, 8]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 0 true = [[1, 3], [3, 4], [6, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 1 false = [[0], [3], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 1 true = [[3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 3 false = [[1], [4], [6, 7], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 3 true = [[0, 1], [6, 7], [7, 8], [0, 4, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 7], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 4 false = [[3], [0, 1], [6, 7], [7, 8], [0, 6, 8]] := rfl
  have hn0_4 : isNormCNF [[3], [0, 1], [6, 7], [7, 8], [0, 6, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 4 true = [[0, 1], [1, 3], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 3], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 6 false = [[7], [0, 1], [1, 3], [3, 4], [0, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 6 true = [[0, 1], [1, 3], [3, 4], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 3], [3, 4], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 7 false = [[6], [8], [0, 1], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [0, 1], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 7 true = [[0, 1], [1, 3], [3, 4], [0, 4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 3], [3, 4], [0, 4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 8 false = [[7], [0, 1], [1, 3], [3, 4], [0, 4, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 8 true = [[0, 1], [1, 3], [3, 4], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 4], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km3 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1304)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km4 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1299)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1314)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1321) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1314) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1299)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km3 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1304) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1321) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1306) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1304) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1304)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km3 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1321) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1306) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1299)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1299) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1299)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1321) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1317) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1297)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1320) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1301)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1318) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1297) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1297)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1323 : FcLB (evalCNF [[1], [7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1277

theorem s_COVER_W5_1324 : FcLB (evalCNF [[7], [4, 5]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_299

theorem s_COVER_W5_1325 : FcLB (evalCNF [[4, 5], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1324

theorem s_COVER_W5_1326 : FcLB (evalCNF [[7, 8], [5, 6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_999

theorem s_COVER_W5_1327 : FcLB (evalCNF [[8], [4, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_172

theorem s_COVER_W5_1328 : FcLB (evalCNF [[7], [4, 5], [4, 6]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1257

theorem s_COVER_W5_1329 : FcLB (evalCNF [[6, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1330 : FcLB (evalCNF [[5], [6, 8], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1329

theorem s_COVER_W5_1331 : FcLB (evalCNF [[4, 5], [4, 8], [5, 7], [7, 8]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1332 : FcLB (evalCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]]) 6 :=
  have hn : isNormCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 4 false = [[5], [6, 8], [7, 8]] := rfl
  have hn0_4 : isNormCNF [[5], [6, 8], [7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 4 true = [[7, 8], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[7, 8], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 5 false = [[4], [6, 7], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[4], [6, 7], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 5 true = [[7, 8], [4, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[7, 8], [4, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 6 false = [[4, 5], [4, 8], [5, 7], [7, 8]] := rfl
  have hn0_6 : isNormCNF [[4, 5], [4, 8], [5, 7], [7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 6 true = [[4, 5], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 7 false = [[8], [4, 5], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[8], [4, 5], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 7 true = [[4, 5], [4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 8 false = [[7], [4, 5], [4, 6]] := rfl
  have hr1_8 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 8 true = [[4, 5], [5, 6, 7]] := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1326) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1326)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1326) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1326)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1331) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1325) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1331) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1258)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1328) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1259)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1333 : FcLB (evalCNF [[4, 5], [7, 8], [5, 6, 7], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1332

theorem s_COVER_W5_1334 : FcLB (evalCNF [[1], [4, 5], [7, 8], [5, 6, 7], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1333

theorem s_COVER_W5_1335 : FcLB (evalCNF [[0, 1], [1, 3], [0, 4, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1281

theorem s_COVER_W5_1336 : FcLB (evalCNF [[0, 1], [1, 3], [0, 4, 6], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1319 s_COVER_W5_1335

theorem s_COVER_W5_1337 : FcLB (evalCNF [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1336

theorem s_COVER_W5_1338 : FcLB (evalCNF [[0, 1], [1, 3], [5, 6], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1339 : FcLB (evalCNF [[8], [0, 1], [1, 3], [5, 6], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1338

theorem s_COVER_W5_1340 : FcLB (evalCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]]) 11 :=
  have hn : isNormCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 0 false = [[1], [7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 0 true = [[1, 3], [7, 8], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [7, 8], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 1 false = [[0], [3], [7, 8], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [7, 8], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 1 true = [[7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 3 false = [[1], [4, 5], [7, 8], [5, 6, 7], [0, 4, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [7, 8], [5, 6, 7], [0, 4, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 3 true = [[0, 1], [7, 8], [5, 6, 7], [0, 4, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [7, 8], [5, 6, 7], [0, 4, 6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 4 false = [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [1, 3], [3, 5], [7, 8], [0, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 4 true = [[0, 1], [1, 3], [7, 8], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 3], [7, 8], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 5 false = [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 5 true = [[0, 1], [1, 3], [7, 8], [0, 4, 6, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 3], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 6 false = [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 6 true = [[0, 1], [1, 3], [7, 8], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 7 false = [[8], [0, 1], [1, 3], [5, 6], [3, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[8], [0, 1], [1, 3], [5, 6], [3, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 7 true = [[0, 1], [1, 3], [3, 4, 5], [0, 4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 3], [3, 4, 5], [0, 4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 8 false = [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 3], [7, 8], [3, 4, 5], [5, 6, 7], [0, 4, 6, 8]] 8 true = [[0, 1], [1, 3], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 4, 5], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km3 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1278)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1295) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1286)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1323)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284) (fg_km3 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1323) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1323)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1295) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1278)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1278)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1278)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1278) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1278)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1295) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1295) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1334) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1295) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1295)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1286)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km3 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1286) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1286)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km3 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1322) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1322)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284) (fg_km3 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1284)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1011)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1337) (fg_km5 hn hn1_8 hr0_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1339 rfl (le_of_ble rfl) s_COVER_W5_1284) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1284) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1284)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1341 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_315

theorem s_COVER_W5_1342 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 false = [[3], [9], [4, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 true = [[3, 4], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 false = [[1], [4], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 true = [[1, 9], [4, 6], [6, 7], [7, 9]] := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 false = [[3], [6], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 true = [[1, 3], [1, 9], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 false = [[4], [7], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[4], [7], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 true = [[1, 3], [1, 9], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 false = [[6], [9], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 true = [[1, 3], [1, 9], [3, 4], [4, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 false = [[1], [7], [3, 4], [4, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [3, 4], [4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 true = [[1, 3], [3, 4], [4, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4], [4, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_391 rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_374)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_374) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_432 rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_426) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_426)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_388 rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_373) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_434 rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_376) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_376)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_437 rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_375) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_428) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_428)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1343 : FcLB (evalCNF [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1342

theorem s_COVER_W5_1344 : FcLB (evalCNF [[9], [0, 4]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_451

theorem s_COVER_W5_1345 : FcLB (evalCNF [[0, 4], [7, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1344

theorem s_COVER_W5_1346 : FcLB (evalCNF [[1], [0, 4], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1345

theorem s_COVER_W5_1347 : FcLB (evalCNF [[0, 4], [1, 3], [7, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_356 s_COVER_W5_1014 s_COVER_W5_361 s_COVER_W5_1346 s_COVER_W5_366

theorem s_COVER_W5_1348 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1347

theorem s_COVER_W5_1349 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1347

theorem s_COVER_W5_1350 : FcLB (evalCNF [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_419

theorem s_COVER_W5_1351 : FcLB (evalCNF [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_424

theorem s_COVER_W5_1352 : FcLB (evalCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]]) 11 :=
  have hn : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 0 false = [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 0 true = [[1, 3], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 1 false = [[3], [0, 9], [7, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hr1_1 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 1 true = [[7, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hr0_3 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 3 false = [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [7, 9], [0, 4, 6], [5, 6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 3 true = [[7, 9], [0, 1, 9], [0, 4, 6], [5, 6, 7]] := rfl
  have hn1_3 : isNormCNF [[7, 9], [0, 1, 9], [0, 4, 6], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 4 false = [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [1, 3], [3, 5], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 4 true = [[1, 3], [7, 9], [0, 1, 9], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 5 false = [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] := rfl
  have hn0_5 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 5 true = [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 6 false = [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn0_6 : isNormCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 6 true = [[1, 3], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 7 false = [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]] := rfl
  have hn0_7 : isNormCNF [[9], [1, 3], [5, 6], [0, 4, 6], [3, 4, 5]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 7 true = [[1, 3], [0, 1, 9], [0, 4, 6], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [0, 1, 9], [0, 4, 6], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 9 false = [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [1, 3], [0, 4, 6], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [7, 9], [0, 1, 9], [0, 4, 6], [3, 4, 5], [5, 6, 7]] 9 true = [[1, 3], [0, 4, 6], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [0, 4, 6], [3, 4, 5], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1349)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1350) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_408) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_325) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_325)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_425) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1351) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_316) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1341)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_370) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_543) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1349)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_480) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_317)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_479) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_420) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_308)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1353 : FcLB (evalCNF [[0], [6, 7]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1287

theorem s_COVER_W5_1354 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1353

theorem s_COVER_W5_1355 : FcLB (evalCNF [[6, 7], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1356 : FcLB (evalCNF [[6, 7], [0, 6, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1355

theorem s_COVER_W5_1357 : FcLB (evalCNF [[6, 7], [7, 8, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1265

theorem s_COVER_W5_1358 : FcLB (evalCNF [[0, 6], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1359 : FcLB (evalCNF [[0, 9], [0, 6, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1358

theorem s_COVER_W5_1360 : FcLB (evalCNF [[6, 7], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1361 : FcLB (evalCNF [[9], [6, 7], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1360

theorem s_COVER_W5_1362 : FcLB (evalCNF [[0], [6, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1265

theorem s_COVER_W5_1363 : FcLB (evalCNF [[6], [0, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_832

theorem s_COVER_W5_1364 : FcLB (evalCNF [[0, 6], [0, 9], [6, 7], [7, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1365 : FcLB (evalCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]]) 6 :=
  have hn : isNormCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 false = [[9], [6, 7], [6, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [6, 7], [6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 true = [[6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[6, 7], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 false = [[7], [0, 8], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 8], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 true = [[0, 9], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 false = [[6], [0, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 true = [[0, 9], [0, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [0, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 false = [[0, 6], [0, 9], [6, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [0, 9], [6, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 true = [[0, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 false = [[0], [6, 7], [7, 8]] := rfl
  have hr1_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 true = [[6, 7], [0, 6, 8]] := rfl
  cnf_first_gate (vs := [0, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1357) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1357)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1359) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1359)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1364) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1354) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1364) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1354)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1359) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1359)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1362) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1356)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1366 : FcLB (evalCNF [[0, 9], [0, 6, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_119

theorem s_COVER_W5_1367 : FcLB (evalCNF [[0, 9], [0, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1365 s_COVER_W5_1366

theorem s_COVER_W5_1368 : FcLB (evalCNF [[0, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1367

theorem s_COVER_W5_1369 : FcLB (evalCNF [[0, 1, 9], [5, 6, 7], [7, 8, 9], [0, 4, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1368

theorem s_COVER_W5_1370 : FcLB (evalCNF [[6], [0, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_88

theorem s_COVER_W5_1371 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1370

theorem s_COVER_W5_1372 : FcLB (evalCNF [[0, 8], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1373 : FcLB (evalCNF [[0, 9], [0, 6, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1372

theorem s_COVER_W5_1374 : FcLB (evalCNF [[0, 9], [7, 8, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_43

theorem s_COVER_W5_1375 : FcLB (evalCNF [[0, 6], [6, 7]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1376 : FcLB (evalCNF [[6, 7], [0, 6, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1375

theorem s_COVER_W5_1377 : FcLB (evalCNF [[0, 8], [0, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1378 : FcLB (evalCNF [[7], [0, 8], [0, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1377

theorem s_COVER_W5_1379 : FcLB (evalCNF [[6], [0, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_43

theorem s_COVER_W5_1380 : FcLB (evalCNF [[6, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1381 : FcLB (evalCNF [[0], [6, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1380

theorem s_COVER_W5_1382 : FcLB (evalCNF [[0, 6], [0, 9], [6, 7], [7, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1383 : FcLB (evalCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]]) 6 :=
  have hn : isNormCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 false = [[9], [6, 7], [6, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [6, 7], [6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 true = [[6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[6, 7], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 false = [[7], [0, 8], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 8], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 true = [[0, 9], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 false = [[6], [0, 9], [8, 9]] := rfl
  have hr1_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 true = [[0, 9], [0, 6, 8]] := rfl
  have hr0_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 false = [[0, 6], [0, 9], [6, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [0, 9], [6, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 true = [[0, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 false = [[0], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[0], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 true = [[6, 7], [0, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [0, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1382) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1371) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1382) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1371)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1376) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1378) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1379) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1376) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1381) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1376)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1384 : FcLB (evalCNF [[6, 7], [0, 6, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1315

theorem s_COVER_W5_1385 : FcLB (evalCNF [[6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1383 s_COVER_W5_1384

theorem s_COVER_W5_1386 : FcLB (evalCNF [[6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1385

theorem s_COVER_W5_1387 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [0, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1388 : FcLB (evalCNF [[0, 4], [1, 3], [3, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1389 : FcLB (evalCNF [[1, 3], [3, 4], [0, 4, 6]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1388

theorem s_COVER_W5_1390 : FcLB (evalCNF [[1, 3], [3, 4], [0, 1, 9], [0, 4, 6]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1387 s_COVER_W5_1389

theorem s_COVER_W5_1391 : FcLB (evalCNF [[1, 3], [3, 4], [0, 1, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1390

theorem s_COVER_W5_1392 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 false = [[3], [9], [4, 6], [6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6], [6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 1 true = [[3, 4], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 false = [[1], [4], [6, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 3 true = [[1, 9], [4, 6], [6, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 6], [6, 7], [7, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 false = [[3], [6], [1, 9], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6], [1, 9], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 4 true = [[1, 3], [1, 9], [6, 7], [7, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [6, 7], [7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 false = [[4], [7], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[4], [7], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 6 true = [[1, 3], [1, 9], [3, 4], [7, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 4], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 false = [[6], [9], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [9], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 7 true = [[1, 3], [1, 9], [3, 4], [4, 6]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [3, 4], [4, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 false = [[1], [7], [3, 4], [4, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [7], [3, 4], [4, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4], [4, 6], [6, 7], [7, 9]] 9 true = [[1, 3], [3, 4], [4, 6], [6, 7]] := rfl
  cnf_first_gate (vs := [1, 3, 4, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_512 rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_505)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_385 rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_372)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_372) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_509 rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_429) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_515 rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_506)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_506) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_440 rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_371) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_427)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1393 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [6, 7], [4, 6, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1392

theorem s_COVER_W5_1394 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 8], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 false = [[7], [8]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 8], [7, 8]] 6 true = [[7, 8]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 false = [[6], [8]] := rfl
  have hn0_7 : isNormCNF [[6], [8]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 8], [7, 8]] 7 true = [[6, 8]] := rfl
  have hn1_7 : isNormCNF [[6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 false = [[6], [7]] := rfl
  have hn0_8 : isNormCNF [[6], [7]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 8], [7, 8]] 8 true = [[6, 7]] := rfl
  have hn1_8 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1290) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1290) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1288) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1290) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1290) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1288) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1288)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1289) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1287) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1289) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1287)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_COVER_W5_1395 : FcLB (evalCNF [[6, 7], [6, 8], [7, 8, 9]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1394

theorem s_COVER_W5_1396 : FcLB (evalCNF [[6, 7], [0, 6, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1395

theorem s_COVER_W5_1397 : FcLB (evalCNF [[6, 7], [7, 8, 9], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1396

theorem s_COVER_W5_1398 : FcLB (evalCNF [[3, 4], [6, 7], [7, 8, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1397

theorem s_COVER_W5_1399 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1319

theorem s_COVER_W5_1400 : FcLB (evalCNF [[6, 7], [7, 8], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1315

theorem s_COVER_W5_1401 : FcLB (evalCNF [[3, 4], [6, 7], [7, 8], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1400

theorem s_COVER_W5_1402 : FcLB (evalCNF [[8], [0, 1], [1, 3], [3, 4]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_986

theorem s_COVER_W5_1403 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [7, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1402

theorem s_COVER_W5_1404 : FcLB (evalCNF [[6, 7], [7, 8], [0, 4, 6, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1312

theorem s_COVER_W5_1405 : FcLB (evalCNF [[0, 1], [6, 7], [7, 8], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1404

theorem s_COVER_W5_1406 : FcLB (evalCNF [[6], [0, 1], [1, 3], [3, 4]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_986

theorem s_COVER_W5_1407 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [6, 7]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1406

theorem s_COVER_W5_1408 : FcLB (evalCNF [[0, 1], [6, 7], [7, 8], [0, 6, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1302

theorem s_COVER_W5_1409 : FcLB (evalCNF [[3], [0, 1], [6, 7], [7, 8], [0, 6, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1408

theorem s_COVER_W5_1410 : FcLB (evalCNF [[3, 4], [6, 7], [7, 8], [4, 6, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1275

theorem s_COVER_W5_1411 : FcLB (evalCNF [[1], [3, 4], [6, 7], [7, 8], [4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1410

theorem s_COVER_W5_1412 : FcLB (evalCNF [[6], [8], [0, 1], [1, 3], [3, 4]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1406

theorem s_COVER_W5_1413 : FcLB (evalCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1296

theorem s_COVER_W5_1414 : FcLB (evalCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 6]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1387

theorem s_COVER_W5_1415 : FcLB (evalCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 0 false = [[1], [3, 4], [6, 7], [7, 8], [4, 6, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [3, 4], [6, 7], [7, 8], [4, 6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 0 true = [[1, 3], [3, 4], [6, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 1 false = [[0], [3], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 1 true = [[3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 3 false = [[1], [4], [6, 7], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 3 true = [[0, 1], [6, 7], [7, 8], [0, 4, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 7], [7, 8], [0, 4, 6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 4 false = [[3], [0, 1], [6, 7], [7, 8], [0, 6, 8]] := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 4 true = [[0, 1], [1, 3], [6, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 3], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 6 false = [[7], [0, 1], [1, 3], [3, 4], [0, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 6 true = [[0, 1], [1, 3], [3, 4], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [1, 3], [3, 4], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 7 false = [[6], [8], [0, 1], [1, 3], [3, 4]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [0, 1], [1, 3], [3, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 7 true = [[0, 1], [1, 3], [3, 4], [0, 4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 3], [3, 4], [0, 4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 8 false = [[7], [0, 1], [1, 3], [3, 4], [0, 4, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [0, 1], [1, 3], [3, 4], [0, 4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] 8 true = [[0, 1], [1, 3], [3, 4], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 4], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km4 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1401)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km4 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1405) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1411) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1414) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1407)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1405) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1401)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km3 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1403) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1401)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1414) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1407) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1401) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1401)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km4 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1405)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1403) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1403)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1414) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1407) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1405) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1405)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1403)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1409) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1414) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1407)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1399)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1413) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1403) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1403)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1412) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1399) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1399)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1416 : FcLB (evalCNF [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1385

theorem s_COVER_W5_1417 : FcLB (evalCNF [[7], [0, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_112

theorem s_COVER_W5_1418 : FcLB (evalCNF [[0, 9], [6, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1417

theorem s_COVER_W5_1419 : FcLB (evalCNF [[6, 7], [7, 8, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_430

theorem s_COVER_W5_1420 : FcLB (evalCNF [[7], [0, 8], [0, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1372

theorem s_COVER_W5_1421 : FcLB (evalCNF [[0, 6], [0, 9], [6, 7], [7, 9]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1422 : FcLB (evalCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]]) 6 :=
  have hn : isNormCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 false = [[9], [6, 7], [6, 8]] := rfl
  have hn0_0 : isNormCNF [[9], [6, 7], [6, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 0 true = [[6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[6, 7], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 false = [[7], [0, 8], [0, 9]] := rfl
  have hr1_6 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 6 true = [[0, 9], [7, 8, 9]] := rfl
  have hr0_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 false = [[6], [0, 9], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [0, 9], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 7 true = [[0, 9], [0, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [0, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 false = [[0, 6], [0, 9], [6, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [0, 9], [6, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 8 true = [[0, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 false = [[0], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[0], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [6, 7], [0, 6, 8], [7, 8, 9]] 9 true = [[6, 7], [0, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [0, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1419) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1361) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1419) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1419)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1420) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1374) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1374)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1363) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1373) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1373)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1421) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1421) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1418) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1418)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1423 : FcLB (evalCNF [[0, 9], [6, 7], [7, 8, 9], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1422

theorem s_COVER_W5_1424 : FcLB (evalCNF [[3], [0, 9], [6, 7], [7, 8, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1423

theorem s_COVER_W5_1425 : FcLB (evalCNF [[1, 3], [3, 4], [0, 4, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1388

theorem s_COVER_W5_1426 : FcLB (evalCNF [[1, 3], [3, 4], [0, 1, 9], [0, 4, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1296 s_COVER_W5_1425

theorem s_COVER_W5_1427 : FcLB (evalCNF [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1426

theorem s_COVER_W5_1428 : FcLB (evalCNF [[1, 3], [3, 4], [8, 9], [0, 1, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1429 : FcLB (evalCNF [[6], [1, 3], [3, 4], [8, 9], [0, 1, 9]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1428

theorem s_COVER_W5_1430 : FcLB (evalCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]]) 11 :=
  have hn : isNormCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 0 false = [[1, 3], [1, 9], [3, 4], [6, 7], [4, 6, 8], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [3, 4], [6, 7], [4, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 0 true = [[1, 3], [3, 4], [6, 7], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 1 false = [[3], [0, 9], [6, 7], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 1 true = [[3, 4], [6, 7], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn1_1 : isNormCNF [[3, 4], [6, 7], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 3 false = [[1], [4], [6, 7], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4], [6, 7], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 3 true = [[6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] := rfl
  have hn1_3 : isNormCNF [[6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 4 false = [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[3], [6, 7], [0, 1, 9], [0, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 4 true = [[1, 3], [6, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [6, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 6 false = [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]] := rfl
  have hn0_6 : isNormCNF [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 6 true = [[1, 3], [3, 4], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [3, 4], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 7 false = [[6], [1, 3], [3, 4], [8, 9], [0, 1, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [1, 3], [3, 4], [8, 9], [0, 1, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 7 true = [[1, 3], [3, 4], [0, 1, 9], [0, 4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [3, 4], [0, 1, 9], [0, 4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 8 false = [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] := rfl
  have hn0_8 : isNormCNF [[1, 3], [3, 4], [6, 7], [7, 9], [0, 1, 9], [0, 4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 8 true = [[1, 3], [3, 4], [6, 7], [0, 1, 9]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 9 false = [[0, 1], [1, 3], [3, 4], [6, 7], [7, 8], [0, 4, 6, 8]] := rfl
  have hr1_9 : restrictCNF [[1, 3], [3, 4], [6, 7], [0, 1, 9], [7, 8, 9], [0, 4, 6, 8]] 9 true = [[1, 3], [3, 4], [6, 7], [0, 4, 6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4], [6, 7], [0, 4, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km4 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km3 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km3 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km4 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1398) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1398) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1398) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1398) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1398) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1424) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1398)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km4 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1386)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1386) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1386)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1386)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391) (fg_km3 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1416) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391) (fg_km6 hn hn1_6 hr1_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1429 rfl (le_of_ble rfl) s_COVER_W5_1391) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1391)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1427) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1391) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1391)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1391)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_442) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1415)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1431 : FcLB (evalCNF [[5, 7], [0, 4, 8], [3, 4, 5], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_899

theorem s_COVER_W5_1432 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 false = [[1], [8], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 true = [[1, 3], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 false = [[0], [3], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 true = [[0, 8], [3, 5], [5, 7], [7, 8]] := rfl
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
  have hn1_7 : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 false = [[0], [7], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[0], [7], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 true = [[0, 1], [1, 3], [3, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1433 : FcLB (evalCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1432

theorem s_COVER_W5_1434 : FcLB (evalCNF [[5], [0, 4]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1015

theorem s_COVER_W5_1435 : FcLB (evalCNF [[0, 4], [5, 7]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1434

theorem s_COVER_W5_1436 : FcLB (evalCNF [[3], [0, 4], [5, 7]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1435

theorem s_COVER_W5_1437 : FcLB (evalCNF [[0, 4], [1, 3], [5, 7], [3, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_450 s_COVER_W5_449 s_COVER_W5_937 s_COVER_W5_1436 s_COVER_W5_942

theorem s_COVER_W5_1438 : FcLB (evalCNF [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1437

theorem s_COVER_W5_1439 : FcLB (evalCNF [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1437

theorem s_COVER_W5_1440 : FcLB (evalCNF [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_988

theorem s_COVER_W5_1441 : FcLB (evalCNF [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_993

theorem s_COVER_W5_1442 : FcLB (evalCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 0 false = [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 0 true = [[1, 3], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 1 false = [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 1 true = [[5, 7], [0, 4, 8], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [0, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 3 false = [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]] := rfl
  have hr1_3 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 3 true = [[5, 7], [0, 1, 9], [0, 4, 8], [7, 8, 9]] := rfl
  have hr0_4 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 4 false = [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 4 true = [[1, 3], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 5 false = [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 5 true = [[1, 3], [0, 1, 9], [0, 4, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [0, 1, 9], [0, 4, 8], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 7 false = [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 7 true = [[1, 3], [0, 1, 9], [0, 4, 8], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [0, 1, 9], [0, 4, 8], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 8 false = [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 8 true = [[1, 3], [5, 7], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 9 false = [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 9 true = [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1433)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1438)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1441) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1431)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1440) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1433) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1439)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1439)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1443 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1444 : FcLB (evalCNF [[7], [1, 3], [1, 9], [3, 4], [4, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1443

theorem s_COVER_W5_1445 : FcLB (evalCNF [[1, 9], [4, 8], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1446 : FcLB (evalCNF [[1, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_922

theorem s_COVER_W5_1447 : FcLB (evalCNF [[7], [1, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1446

theorem s_COVER_W5_1448 : FcLB (evalCNF [[8], [5, 7]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_458

theorem s_COVER_W5_1449 : FcLB (evalCNF [[4, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1448

theorem s_COVER_W5_1450 : FcLB (evalCNF [[9], [4, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1449

theorem s_COVER_W5_1451 : FcLB (evalCNF [[7], [9], [4, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_915

theorem s_COVER_W5_1452 : FcLB (evalCNF [[1, 9], [4, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1445 s_COVER_W5_908 s_COVER_W5_1447 s_COVER_W5_1450 s_COVER_W5_1451

theorem s_COVER_W5_1453 : FcLB (evalCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 9 :=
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
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 4 true = [[1, 3], [1, 9], [5, 7], [7, 8, 9]] := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 5 false = [[7], [1, 3], [1, 9], [3, 4], [4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [1, 3], [1, 9], [3, 4], [4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 5 true = [[1, 3], [1, 9], [4, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [4, 8], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 7 false = [[5], [1, 3], [1, 9], [4, 8], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 3], [1, 9], [4, 8], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 7 true = [[1, 3], [1, 9], [4, 8], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [4, 8], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 8 false = [[4], [1, 3], [1, 9], [5, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 8 true = [[1, 3], [1, 9], [5, 7], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [5, 7], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 9 false = [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 9 true = [[1, 3], [4, 8], [5, 7], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [4, 8], [5, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_930) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1452) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1094) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1094)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1444) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1094) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1094)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1094) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1094)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1094) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1094)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_945) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_976) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1094) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1094)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1444) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1444) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_945) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_976) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_945) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_976)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1444) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1444) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1454 : FcLB (evalCNF [[4, 6, 8], [5, 6, 7], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1276

theorem s_COVER_W5_1455 : FcLB (evalCNF [[1, 9], [4, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1454

theorem s_COVER_W5_1456 : FcLB (evalCNF [[3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1277

theorem s_COVER_W5_1457 : FcLB (evalCNF [[4, 5], [4, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_422

theorem s_COVER_W5_1458 : FcLB (evalCNF [[3, 4, 5], [4, 6, 8], [5, 6, 7]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1457

theorem s_COVER_W5_1459 : FcLB (evalCNF [[1, 3], [3, 4, 5], [4, 6, 8], [5, 6, 7]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1458

theorem s_COVER_W5_1460 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 false = [[3], [9], [5, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [5, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 true = [[3, 5], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 false = [[1], [5], [6, 8], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [6, 8], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 true = [[1, 9], [5, 6], [6, 8], [8, 9]] := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 false = [[3], [6], [1, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [1, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 true = [[1, 3], [1, 9], [6, 8], [8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [6, 8], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 false = [[5], [8], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [8], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 true = [[1, 3], [1, 9], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 false = [[6], [9], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 true = [[1, 3], [1, 9], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 false = [[1], [8], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [8], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 true = [[1, 3], [3, 5], [5, 6], [6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [5, 6], [6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_76 rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_65)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_65) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_143 rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_130) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_79 rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_66) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_66)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_73 rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_131) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_67)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1461 : FcLB (evalCNF [[1, 3], [1, 9], [5, 6], [8, 9], [3, 4, 5], [4, 6, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1460

theorem s_COVER_W5_1462 : FcLB (evalCNF [[7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1332 s_COVER_W5_1293

theorem s_COVER_W5_1463 : FcLB (evalCNF [[1], [7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1462

theorem s_COVER_W5_1464 : FcLB (evalCNF [[4], [7, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1288

theorem s_COVER_W5_1465 : FcLB (evalCNF [[4, 5], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1464

theorem s_COVER_W5_1466 : FcLB (evalCNF [[6, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1467 : FcLB (evalCNF [[7, 8], [4, 6, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1466

theorem s_COVER_W5_1468 : FcLB (evalCNF [[7, 8], [5, 6, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1380

theorem s_COVER_W5_1469 : FcLB (evalCNF [[4, 5], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1470 : FcLB (evalCNF [[4, 5], [4, 6, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1469

theorem s_COVER_W5_1471 : FcLB (evalCNF [[4], [6, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1380

theorem s_COVER_W5_1472 : FcLB (evalCNF [[4, 5], [4, 8], [5, 7], [7, 8]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1473 : FcLB (evalCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]]) 6 :=
  have hn : isNormCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] = true := rfl
  have hr0_4 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 4 false = [[5], [6, 8], [7, 8]] := rfl
  have hn0_4 : isNormCNF [[5], [6, 8], [7, 8]] = true := rfl
  have hr1_4 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 4 true = [[7, 8], [5, 6, 7]] := rfl
  have hn1_4 : isNormCNF [[7, 8], [5, 6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 5 false = [[4], [6, 7], [7, 8]] := rfl
  have hr1_5 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 5 true = [[7, 8], [4, 6, 8]] := rfl
  have hr0_6 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 6 false = [[4, 5], [4, 8], [5, 7], [7, 8]] := rfl
  have hn0_6 : isNormCNF [[4, 5], [4, 8], [5, 7], [7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 6 true = [[4, 5], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[4, 5], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 7 false = [[8], [4, 5], [5, 6]] := rfl
  have hn0_7 : isNormCNF [[8], [4, 5], [5, 6]] = true := rfl
  have hr1_7 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 7 true = [[4, 5], [4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[4, 5], [4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 8 false = [[7], [4, 5], [4, 6]] := rfl
  have hn0_8 : isNormCNF [[7], [4, 5], [4, 6]] = true := rfl
  have hr1_8 : restrictCNF [[4, 5], [7, 8], [4, 6, 8], [5, 6, 7]] 8 true = [[4, 5], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[4, 5], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [4, 5, 6, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1467) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1468) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1468) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1468)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1330) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1468) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1468)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1467) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1467) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1467)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1471) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1467) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1467)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1470) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1470)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1472) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1472) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1465) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1465)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1327) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1470) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1470)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_W5_1474 : FcLB (evalCNF [[4, 5], [5, 6], [4, 6, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_304

theorem s_COVER_W5_1475 : FcLB (evalCNF [[4, 5], [4, 6, 8], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1474

theorem s_COVER_W5_1476 : FcLB (evalCNF [[4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1473 s_COVER_W5_1475

theorem s_COVER_W5_1477 : FcLB (evalCNF [[1], [4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1476

theorem s_COVER_W5_1478 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1479 : FcLB (evalCNF [[3, 5], [5, 6], [6, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1480 : FcLB (evalCNF [[5], [1, 3], [1, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_513

theorem s_COVER_W5_1481 : FcLB (evalCNF [[5], [8], [1, 3], [1, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1480

theorem s_COVER_W5_1482 : FcLB (evalCNF [[3, 5], [5, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1483 : FcLB (evalCNF [[1], [3, 5], [5, 6]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1482

theorem s_COVER_W5_1484 : FcLB (evalCNF [[1], [8], [3, 5], [5, 6]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1483

theorem s_COVER_W5_1485 : FcLB (evalCNF [[5, 6], [6, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1486 : FcLB (evalCNF [[9], [5, 6], [6, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1485

theorem s_COVER_W5_1487 : FcLB (evalCNF [[3], [9], [5, 6], [6, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1486

theorem s_COVER_W5_1488 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 false = [[3], [9], [5, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [5, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 true = [[3, 5], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 false = [[1], [5], [6, 8], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [6, 8], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 true = [[1, 9], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 false = [[3], [6], [1, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [1, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 true = [[1, 3], [1, 9], [6, 8], [8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [6, 8], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 false = [[5], [8], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [8], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 true = [[1, 3], [1, 9], [3, 5], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 5], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 false = [[6], [9], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 true = [[1, 3], [1, 9], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 false = [[1], [8], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [8], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 true = [[1, 3], [3, 5], [5, 6], [6, 8]] := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_140 rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_129)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_129) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1489 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1488

theorem s_COVER_W5_1490 : FcLB (evalCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 1 false = [[3], [9], [4, 6, 8], [5, 6, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 1 true = [[3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 3 false = [[1], [4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 3 true = [[1, 9], [4, 6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 4 false = [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[1, 3], [1, 9], [3, 5], [6, 8], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 4 true = [[1, 3], [1, 9], [5, 6, 7], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [5, 6, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 5 false = [[1, 3], [1, 9], [3, 4], [6, 7], [4, 6, 8], [7, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[1, 3], [1, 9], [3, 4], [6, 7], [4, 6, 8], [7, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 5 true = [[1, 3], [1, 9], [4, 6, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [4, 6, 8], [7, 8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 6 false = [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 6 true = [[1, 3], [1, 9], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 3], [1, 9], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 7 false = [[1, 3], [1, 9], [5, 6], [8, 9], [3, 4, 5], [4, 6, 8]] := rfl
  have hn0_7 : isNormCNF [[1, 3], [1, 9], [5, 6], [8, 9], [3, 4, 5], [4, 6, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 7 true = [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 8 false = [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn0_8 : isNormCNF [[1, 3], [1, 9], [4, 6], [7, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 8 true = [[1, 3], [1, 9], [3, 4, 5], [5, 6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [3, 4, 5], [5, 6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 9 false = [[1], [7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]] := rfl
  have hn0_9 : isNormCNF [[1], [7, 8], [3, 4, 5], [4, 6, 8], [5, 6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 4, 5], [4, 6, 8], [5, 6, 7], [7, 8, 9]] 9 true = [[1, 3], [3, 4, 5], [4, 6, 8], [5, 6, 7]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 4, 5], [4, 6, 8], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1455) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1489) (fg_km3 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km3 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1461) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1456) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1456)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1455) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1455) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1455)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1455) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1455)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1477) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1455) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1455)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1489) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1489) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1461) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1489) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1461) (fg_km4 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1461)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1489) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km4 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1461) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1393)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1393) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1461) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1453) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1461) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1463) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1459)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1491 : FcLB (evalCNF [[5, 6], [3, 4, 5], [4, 6, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_413

theorem s_COVER_W5_1492 : FcLB (evalCNF [[1, 3], [5, 6], [3, 4, 5], [4, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1491

theorem s_COVER_W5_1493 : FcLB (evalCNF [[1, 3], [5, 6], [3, 4, 5], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1492

theorem s_COVER_W5_1494 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]]) 8 :=
  have hn : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 false = [[3], [9], [5, 6], [6, 8]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [5, 6], [6, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 1 true = [[3, 5], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 false = [[1], [5], [6, 8], [8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [6, 8], [8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 3 true = [[1, 9], [5, 6], [6, 8], [8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 6], [6, 8], [8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 false = [[3], [6], [1, 9], [8, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [6], [1, 9], [8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 5 true = [[1, 3], [1, 9], [6, 8], [8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 3], [1, 9], [6, 8], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 false = [[5], [8], [1, 3], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [8], [1, 3], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 6 true = [[1, 3], [1, 9], [3, 5], [8, 9]] := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 false = [[6], [9], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[6], [9], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 8 true = [[1, 3], [1, 9], [3, 5], [5, 6]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [3, 5], [5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 false = [[1], [8], [3, 5], [5, 6]] := rfl
  have hn0_9 : isNormCNF [[1], [8], [3, 5], [5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [3, 5], [5, 6], [6, 8], [8, 9]] 9 true = [[1, 3], [3, 5], [5, 6], [6, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [3, 5], [5, 6], [6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1487 rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1479) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1479)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_82 rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_69)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_69) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_85 rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_68)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_68) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1481 rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1478) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1478)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1484 rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_67) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_70)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1495 : FcLB (evalCNF [[1, 3], [3, 5], [5, 6], [8, 9], [0, 1, 9], [0, 6, 8]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1494

theorem s_COVER_W5_1496 : FcLB (evalCNF [[1, 3], [8, 9], [0, 1, 9], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_984

theorem s_COVER_W5_1497 : FcLB (evalCNF [[5, 6], [3, 4, 5], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_414

theorem s_COVER_W5_1498 : FcLB (evalCNF [[5, 6], [8, 9], [3, 4, 5], [0, 4, 6, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1497

theorem s_COVER_W5_1499 : FcLB (evalCNF [[8, 9], [0, 1, 9], [0, 4, 6, 8]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_983

end FcKernel.Certs
