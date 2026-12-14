import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c11

namespace FcKernel.Certs

theorem s_K5_p_3000 : FcLB (evalCNF [[3, 10, 14], [6, 9, 13], [9, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1123

theorem s_K5_p_3001 : FcLB (evalCNF [[11, 13], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1323

theorem s_K5_p_3002 : FcLB (evalCNF [[10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1121

theorem s_K5_p_3003 : FcLB (evalCNF [[11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1139

theorem s_K5_p_3004 : FcLB (evalCNF [[9, 10], [13, 14], [10, 12, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1045

theorem s_K5_p_3005 : FcLB (evalCNF [[9, 10], [13, 14], [3, 10, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3004

theorem s_K5_p_3006 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 3 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hr1_3 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 3 true = [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 6 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 6 true = [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 9 false = [[10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 9 true = [[11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 10 false = [[9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 10 true = [[11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 11 false = [[9, 10], [13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 11 true = [[3, 10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 12 false = [[3, 10, 14], [6, 9, 13], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 10, 14], [6, 9, 13], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 12 true = [[9, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 13 false = [[11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[11, 14], [6, 9, 12], [9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 13 true = [[9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 14 false = [[11, 13], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [3, 10, 12], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14], [6, 9, 12, 13]] 14 true = [[9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [3, 6, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3000)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3000)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1315)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3003) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3002)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_2999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3003) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2999) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2999)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3000)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3003) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3005) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3003) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3000)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3000) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3000)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3003) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3003) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3001) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3003)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3007 : FcLB (evalCNF [[11, 13, 14], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3006

theorem s_K5_p_3008 : FcLB (evalCNF [[0, 6], [11, 13, 14], [1, 9, 10, 11], [3, 10, 12, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3007

theorem s_K5_p_3009 : FcLB (evalCNF [[9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1090

theorem s_K5_p_3010 : FcLB (evalCNF [[0], [9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3009

theorem s_K5_p_3011 : FcLB (evalCNF [[10, 11], [10, 14], [4, 11, 14]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_3012 : FcLB (evalCNF [[10, 11], [3, 10, 14], [4, 11, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3011

theorem s_K5_p_3013 : FcLB (evalCNF [[1, 10, 11], [3, 10, 14], [4, 11, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3012

theorem s_K5_p_3014 : FcLB (evalCNF [[1, 10, 11], [3, 10, 14], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3013

theorem s_K5_p_3015 : FcLB (evalCNF [[1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3014

theorem s_K5_p_3016 : FcLB (evalCNF [[6], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3015

theorem s_K5_p_3017 : FcLB (evalCNF [[10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2989

theorem s_K5_p_3018 : FcLB (evalCNF [[1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3017

theorem s_K5_p_3019 : FcLB (evalCNF [[12, 13], [1, 10, 11], [10, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1335

theorem s_K5_p_3020 : FcLB (evalCNF [[12, 13], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3019

theorem s_K5_p_3021 : FcLB (evalCNF [[0], [12, 13], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3020

theorem s_K5_p_3022 : FcLB (evalCNF [[0, 6], [10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3017

theorem s_K5_p_3023 : FcLB (evalCNF [[12, 14], [13, 14], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_3024 : FcLB (evalCNF [[12, 14], [4, 13, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3023

theorem s_K5_p_3025 : FcLB (evalCNF [[3, 12, 14], [4, 13, 14], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3024

theorem s_K5_p_3026 : FcLB (evalCNF [[0, 6], [3, 12, 14], [4, 13, 14], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3025

theorem s_K5_p_3027 : FcLB (evalCNF [[0, 6], [3, 12, 14], [6, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3026

theorem s_K5_p_3028 : FcLB (evalCNF [[0, 6], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3027

theorem s_K5_p_3029 : FcLB (evalCNF [[1, 11], [3, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3030 : FcLB (evalCNF [[1, 11], [3, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3029

theorem s_K5_p_3031 : FcLB (evalCNF [[6], [1, 11], [3, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3030

theorem s_K5_p_3032 : FcLB (evalCNF [[12, 14], [6, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_3033 : FcLB (evalCNF [[3, 12, 14], [6, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3032

theorem s_K5_p_3034 : FcLB (evalCNF [[1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3033

theorem s_K5_p_3035 : FcLB (evalCNF [[12, 13], [3, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_3036 : FcLB (evalCNF [[1, 11], [12, 13], [3, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3035

theorem s_K5_p_3037 : FcLB (evalCNF [[0], [1, 11], [12, 13], [3, 12, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3036

theorem s_K5_p_3038 : FcLB (evalCNF [[0, 6], [3, 12], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3039 : FcLB (evalCNF [[0, 6], [3, 12, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3038

theorem s_K5_p_3040 : FcLB (evalCNF [[11], [0, 6], [3, 12, 14], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3039

theorem s_K5_p_3041 : FcLB (evalCNF [[0, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3033

theorem s_K5_p_3042 : FcLB (evalCNF [[13, 14], [3, 12, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3023

theorem s_K5_p_3043 : FcLB (evalCNF [[0, 6], [13, 14], [3, 12, 14], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3042

theorem s_K5_p_3044 : FcLB (evalCNF [[1], [0, 6], [13, 14], [3, 12, 14], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3043

theorem s_K5_p_3045 : FcLB (evalCNF [[1, 11], [12, 14], [6, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3032

theorem s_K5_p_3046 : FcLB (evalCNF [[0, 6], [1, 11], [12, 14], [6, 12, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3045

theorem s_K5_p_3047 : FcLB (evalCNF [[0, 6], [1, 11], [6, 12, 13], [11, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3048 : FcLB (evalCNF [[3, 14], [6, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3049 : FcLB (evalCNF [[1, 11], [6, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3050 : FcLB (evalCNF [[6], [3, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_3051 : FcLB (evalCNF [[3, 14], [6, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3050

theorem s_K5_p_3052 : FcLB (evalCNF [[11], [3, 14], [6, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3051

theorem s_K5_p_3053 : FcLB (evalCNF [[1], [6, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_89

theorem s_K5_p_3054 : FcLB (evalCNF [[1, 11], [6, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3053

theorem s_K5_p_3055 : FcLB (evalCNF [[14], [1, 11], [6, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3054

theorem s_K5_p_3056 : FcLB (evalCNF [[11], [14], [6, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_534

theorem s_K5_p_3057 : FcLB (evalCNF [[1, 11], [3, 14], [6, 13], [11, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3048 s_K5_p_3049 s_K5_p_3052 s_K5_p_3055 s_K5_p_3056

theorem s_K5_p_3058 : FcLB (evalCNF [[0, 6], [1, 11], [3, 14], [6, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3057

theorem s_K5_p_3059 : FcLB (evalCNF [[3, 12], [11, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3060 : FcLB (evalCNF [[0, 6], [11, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3061 : FcLB (evalCNF [[3], [11, 13]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3

theorem s_K5_p_3062 : FcLB (evalCNF [[3, 12], [11, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3061

theorem s_K5_p_3063 : FcLB (evalCNF [[6], [3, 12], [11, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3062

theorem s_K5_p_3064 : FcLB (evalCNF [[0], [11, 13]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3

theorem s_K5_p_3065 : FcLB (evalCNF [[0, 6], [11, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3064

theorem s_K5_p_3066 : FcLB (evalCNF [[12], [0, 6], [11, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3065

theorem s_K5_p_3067 : FcLB (evalCNF [[6], [12], [11, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_344

theorem s_K5_p_3068 : FcLB (evalCNF [[0, 6], [3, 12], [11, 13], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3059 s_K5_p_3060 s_K5_p_3063 s_K5_p_3066 s_K5_p_3067

theorem s_K5_p_3069 : FcLB (evalCNF [[0, 6], [1, 11], [3, 12], [11, 13], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3068

theorem s_K5_p_3070 : FcLB (evalCNF [[1, 11], [11, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3071 : FcLB (evalCNF [[6], [1, 11], [11, 14], [12, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3070

theorem s_K5_p_3072 : FcLB (evalCNF [[1, 11], [6, 12], [11, 14], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3073 : FcLB (evalCNF [[0, 6], [1, 11], [6, 12], [11, 14], [12, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3071 s_K5_p_3072

theorem s_K5_p_3074 : FcLB (evalCNF [[0, 6], [1, 11], [6, 12], [11, 14], [3, 12, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3073

theorem s_K5_p_3075 : FcLB (evalCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 0 false = [[6], [1, 11], [3, 12, 14], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 11], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 0 true = [[1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 1 false = [[11], [0, 6], [3, 12, 14], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[11], [0, 6], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 1 true = [[0, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 3 false = [[0, 6], [1, 11], [12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [1, 11], [12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 3 true = [[0, 6], [1, 11], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 11], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 6 false = [[0], [1, 11], [12, 13], [3, 12, 14], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 11], [12, 13], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 6 true = [[1, 11], [3, 12, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 11 false = [[1], [0, 6], [13, 14], [3, 12, 14], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1], [0, 6], [13, 14], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 11 true = [[0, 6], [3, 12, 14], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 12 false = [[0, 6], [1, 11], [3, 14], [6, 13], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [1, 11], [3, 14], [6, 13], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 12 true = [[0, 6], [1, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 13 false = [[0, 6], [1, 11], [6, 12], [11, 14], [3, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [1, 11], [6, 12], [11, 14], [3, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 13 true = [[0, 6], [1, 11], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 11], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 14 false = [[0, 6], [1, 11], [3, 12], [11, 13], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [1, 11], [3, 12], [11, 13], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] 14 true = [[0, 6], [1, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3031) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3034) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3034)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3041) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3041) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3041) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3041) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3041) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3040) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3041) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3041)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3047) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3047) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3047) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3047) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3046) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3047) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3069)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3074) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3037) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3037)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3074) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3044) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3044)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3074) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3058)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3074) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3074) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3074)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3076 : FcLB (evalCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3075

theorem s_K5_p_3077 : FcLB (evalCNF [[1, 10], [4, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3078 : FcLB (evalCNF [[1, 10], [4, 13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3077

theorem s_K5_p_3079 : FcLB (evalCNF [[6], [1, 10], [4, 13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3078

theorem s_K5_p_3080 : FcLB (evalCNF [[13, 14], [6, 12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_3081 : FcLB (evalCNF [[4, 13, 14], [6, 12, 13], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3080

theorem s_K5_p_3082 : FcLB (evalCNF [[1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3081

theorem s_K5_p_3083 : FcLB (evalCNF [[12, 13], [4, 13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_3084 : FcLB (evalCNF [[1, 10], [12, 13], [4, 13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3083

theorem s_K5_p_3085 : FcLB (evalCNF [[0], [1, 10], [12, 13], [4, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3084

theorem s_K5_p_3086 : FcLB (evalCNF [[0, 6], [4, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3087 : FcLB (evalCNF [[0, 6], [4, 13, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3086

theorem s_K5_p_3088 : FcLB (evalCNF [[10], [0, 6], [4, 13, 14], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3087

theorem s_K5_p_3089 : FcLB (evalCNF [[0, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3081

theorem s_K5_p_3090 : FcLB (evalCNF [[0, 6], [12, 14], [4, 13, 14], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3024

theorem s_K5_p_3091 : FcLB (evalCNF [[1], [0, 6], [12, 14], [4, 13, 14], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3090

theorem s_K5_p_3092 : FcLB (evalCNF [[1, 10], [13, 14], [6, 12, 13], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3080

theorem s_K5_p_3093 : FcLB (evalCNF [[0, 6], [1, 10], [13, 14], [6, 12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3092

theorem s_K5_p_3094 : FcLB (evalCNF [[0, 6], [1, 10], [6, 12, 13], [10, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3095 : FcLB (evalCNF [[4, 14], [6, 12], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3096 : FcLB (evalCNF [[1, 10], [6, 12], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3097 : FcLB (evalCNF [[6], [4, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1984

theorem s_K5_p_3098 : FcLB (evalCNF [[4, 14], [6, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3097

theorem s_K5_p_3099 : FcLB (evalCNF [[10], [4, 14], [6, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3098

theorem s_K5_p_3100 : FcLB (evalCNF [[1], [6, 12]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_467

theorem s_K5_p_3101 : FcLB (evalCNF [[1, 10], [6, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3100

theorem s_K5_p_3102 : FcLB (evalCNF [[14], [1, 10], [6, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3101

theorem s_K5_p_3103 : FcLB (evalCNF [[10], [14], [6, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_519

theorem s_K5_p_3104 : FcLB (evalCNF [[1, 10], [4, 14], [6, 12], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3095 s_K5_p_3096 s_K5_p_3099 s_K5_p_3102 s_K5_p_3103

theorem s_K5_p_3105 : FcLB (evalCNF [[0, 6], [1, 10], [4, 14], [6, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3104

theorem s_K5_p_3106 : FcLB (evalCNF [[4, 13], [10, 12], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3107 : FcLB (evalCNF [[0, 6], [10, 12], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3108 : FcLB (evalCNF [[10], [4, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1997

theorem s_K5_p_3109 : FcLB (evalCNF [[4, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3108

theorem s_K5_p_3110 : FcLB (evalCNF [[6], [4, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3109

theorem s_K5_p_3111 : FcLB (evalCNF [[0], [10, 12]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_461

theorem s_K5_p_3112 : FcLB (evalCNF [[0, 6], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3111

theorem s_K5_p_3113 : FcLB (evalCNF [[13], [0, 6], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3112

theorem s_K5_p_3114 : FcLB (evalCNF [[6], [13], [10, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_490

theorem s_K5_p_3115 : FcLB (evalCNF [[0, 6], [4, 13], [10, 12], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3106 s_K5_p_3107 s_K5_p_3110 s_K5_p_3113 s_K5_p_3114

theorem s_K5_p_3116 : FcLB (evalCNF [[0, 6], [1, 10], [4, 13], [10, 12], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3115

theorem s_K5_p_3117 : FcLB (evalCNF [[1, 10], [10, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3118 : FcLB (evalCNF [[6], [1, 10], [10, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3117

theorem s_K5_p_3119 : FcLB (evalCNF [[1, 10], [6, 13], [10, 14], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3120 : FcLB (evalCNF [[0, 6], [1, 10], [6, 13], [10, 14], [13, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3118 s_K5_p_3119

theorem s_K5_p_3121 : FcLB (evalCNF [[0, 6], [1, 10], [6, 13], [10, 14], [4, 13, 14]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3120

theorem s_K5_p_3122 : FcLB (evalCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 0 false = [[6], [1, 10], [4, 13, 14], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 10], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 0 true = [[1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 1 false = [[10], [0, 6], [4, 13, 14], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 6], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 1 true = [[0, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [4, 13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 4 false = [[0, 6], [1, 10], [13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [1, 10], [13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 4 true = [[0, 6], [1, 10], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 10], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 6 false = [[0], [1, 10], [12, 13], [4, 13, 14], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 10], [12, 13], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 6 true = [[1, 10], [4, 13, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [4, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 10 false = [[1], [0, 6], [12, 14], [4, 13, 14], [6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 6], [12, 14], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 10 true = [[0, 6], [4, 13, 14], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [4, 13, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 12 false = [[0, 6], [1, 10], [6, 13], [10, 14], [4, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [1, 10], [6, 13], [10, 14], [4, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 12 true = [[0, 6], [1, 10], [4, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 10], [4, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 13 false = [[0, 6], [1, 10], [4, 14], [6, 12], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [1, 10], [4, 14], [6, 12], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 13 true = [[0, 6], [1, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 14 false = [[0, 6], [1, 10], [4, 13], [10, 12], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [1, 10], [4, 13], [10, 12], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [10, 12, 14]] 14 true = [[0, 6], [1, 10], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 10], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3079) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3082) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3082)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3089) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3089) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3089) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3089) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3089) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3088) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3089) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3089)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3094) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3094) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3094) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3094) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3093) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3094) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3116)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3121) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3085) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3085)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3121) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3091) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3091)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3121) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3121) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3121)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3121) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3121) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3121)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3105) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3116) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3105)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3123 : FcLB (evalCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3122

theorem s_K5_p_3124 : FcLB (evalCNF [[1, 10, 11], [6, 12, 13], [10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2989

theorem s_K5_p_3125 : FcLB (evalCNF [[0, 6], [1, 10, 11], [6, 12, 13], [10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3124

theorem s_K5_p_3126 : FcLB (evalCNF [[1, 10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3002

theorem s_K5_p_3127 : FcLB (evalCNF [[0, 6], [1, 10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3126

theorem s_K5_p_3128 : FcLB (evalCNF [[6, 13], [10, 11], [10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_3129 : FcLB (evalCNF [[0, 6], [6, 13], [10, 11], [10, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_81 s_K5_p_3128

theorem s_K5_p_3130 : FcLB (evalCNF [[0, 6], [6, 13], [10, 11], [10, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3129

theorem s_K5_p_3131 : FcLB (evalCNF [[0, 6], [6, 13], [10, 11], [3, 10, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3130

theorem s_K5_p_3132 : FcLB (evalCNF [[0, 6], [6, 13], [1, 10, 11], [3, 10, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3131

theorem s_K5_p_3133 : FcLB (evalCNF [[6, 12], [10, 11], [11, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_445

theorem s_K5_p_3134 : FcLB (evalCNF [[0, 6], [6, 12], [10, 11], [11, 14], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_627 s_K5_p_3133

theorem s_K5_p_3135 : FcLB (evalCNF [[0, 6], [6, 12], [10, 11], [4, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3134

theorem s_K5_p_3136 : FcLB (evalCNF [[0, 6], [6, 12], [10, 11], [4, 11, 14], [3, 10, 12, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3135

theorem s_K5_p_3137 : FcLB (evalCNF [[0, 6], [6, 12], [1, 10, 11], [4, 11, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3136

theorem s_K5_p_3138 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3139 : FcLB (evalCNF [[0, 6], [10, 11], [10, 12], [11, 13], [6, 12, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_545 s_K5_p_3138

theorem s_K5_p_3140 : FcLB (evalCNF [[6], [10, 12], [11, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1063

theorem s_K5_p_3141 : FcLB (evalCNF [[0, 6], [10, 12], [11, 13], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_546 s_K5_p_3060 s_K5_p_3140 s_K5_p_3066 s_K5_p_3067

theorem s_K5_p_3142 : FcLB (evalCNF [[0, 6], [10, 12], [11, 13], [1, 10, 11], [6, 12, 13]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3139 s_K5_p_3141

theorem s_K5_p_3143 : FcLB (evalCNF [[0, 6], [10, 12], [1, 10, 11], [4, 11, 13], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3142

theorem s_K5_p_3144 : FcLB (evalCNF [[0, 6], [1, 10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3143

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3145 : FcLB (evalCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  have hn : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 0 false = [[6], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 0 true = [[1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 1 false = [[0, 6], [10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 1 true = [[0, 6], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 3 false = [[0, 6], [1, 10, 11], [6, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 3 true = [[0, 6], [1, 10, 11], [6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 4 false = [[0, 6], [1, 10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 4 true = [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 6 false = [[0], [12, 13], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [12, 13], [1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 6 true = [[1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 10 false = [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 10 true = [[0, 6], [6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6], [6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 11 false = [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [1, 10], [4, 13, 14], [6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 11 true = [[0, 6], [6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 12 false = [[0, 6], [6, 13], [1, 10, 11], [3, 10, 14], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [6, 13], [1, 10, 11], [3, 10, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 12 true = [[0, 6], [1, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 13 false = [[0, 6], [6, 12], [1, 10, 11], [4, 11, 14], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [6, 12], [1, 10, 11], [4, 11, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 13 true = [[0, 6], [1, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 14 false = [[0, 6], [1, 10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [1, 10, 11], [3, 10, 12], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 14 true = [[0, 6], [1, 10, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 10, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 6, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3018)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3016) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3018) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3018)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3022) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3028) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3028)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3125) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3125) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3127) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3127) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3127) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3127) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3021) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3021)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3076)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3123) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3123)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3132) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3132)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3137) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3144) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3137)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3146 : FcLB (evalCNF [[0, 6], [9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2999

theorem s_K5_p_3147 : FcLB (evalCNF [[3, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3033

theorem s_K5_p_3148 : FcLB (evalCNF [[0, 6], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3147

theorem s_K5_p_3149 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2999

theorem s_K5_p_3150 : FcLB (evalCNF [[12, 14], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1473

theorem s_K5_p_3151 : FcLB (evalCNF [[0, 6], [12, 14], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3150

theorem s_K5_p_3152 : FcLB (evalCNF [[9, 11], [6, 9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9

theorem s_K5_p_3153 : FcLB (evalCNF [[1, 9, 11], [6, 9, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3152

theorem s_K5_p_3154 : FcLB (evalCNF [[1, 9, 11], [11, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3153

theorem s_K5_p_3155 : FcLB (evalCNF [[0, 6], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3154

theorem s_K5_p_3156 : FcLB (evalCNF [[12, 14], [13, 14], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3023

theorem s_K5_p_3157 : FcLB (evalCNF [[1, 9], [12, 14], [13, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3156

theorem s_K5_p_3158 : FcLB (evalCNF [[0, 6], [12, 14], [13, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3156

theorem s_K5_p_3159 : FcLB (evalCNF [[1, 9], [12, 14], [13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_285

theorem s_K5_p_3160 : FcLB (evalCNF [[0], [1, 9], [12, 14], [13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3159

theorem s_K5_p_3161 : FcLB (evalCNF [[0, 6], [12, 14], [13, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3023

theorem s_K5_p_3162 : FcLB (evalCNF [[1], [0, 6], [12, 14], [13, 14], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3161

theorem s_K5_p_3163 : FcLB (evalCNF [[0, 6], [1, 9], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3164 : FcLB (evalCNF [[14], [0, 6], [1, 9], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3163

theorem s_K5_p_3165 : FcLB (evalCNF [[0, 6], [1, 9], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3166 : FcLB (evalCNF [[14], [0, 6], [1, 9], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3165

theorem s_K5_p_3167 : FcLB (evalCNF [[0, 6], [1, 9], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3165

theorem s_K5_p_3168 : FcLB (evalCNF [[1, 9], [13, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1879

theorem s_K5_p_3169 : FcLB (evalCNF [[0], [1, 9], [13, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3168

theorem s_K5_p_3170 : FcLB (evalCNF [[0, 6], [1, 9], [13, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3169

theorem s_K5_p_3171 : FcLB (evalCNF [[1, 9], [12, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1360

theorem s_K5_p_3172 : FcLB (evalCNF [[0], [1, 9], [12, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3171

theorem s_K5_p_3173 : FcLB (evalCNF [[0, 6], [1, 9], [12, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3172

theorem s_K5_p_3174 : FcLB (evalCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 0 false = [[6], [1, 9], [12, 14], [13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 9], [12, 14], [13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 0 true = [[1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 1 false = [[9], [0, 6], [12, 14], [13, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [0, 6], [12, 14], [13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 1 true = [[0, 6], [12, 14], [13, 14], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [12, 14], [13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 6 false = [[0], [1, 9], [12, 14], [13, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 9], [12, 14], [13, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 6 true = [[1, 9], [12, 14], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [12, 14], [13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 9 false = [[1], [0, 6], [12, 14], [13, 14], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[1], [0, 6], [12, 14], [13, 14], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 9 true = [[0, 6], [12, 14], [13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [12, 14], [13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 12 false = [[14], [0, 6], [1, 9], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [0, 6], [1, 9], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 12 true = [[0, 6], [1, 9], [13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 9], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 13 false = [[14], [0, 6], [1, 9], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[14], [0, 6], [1, 9], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 13 true = [[0, 6], [1, 9], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 9], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 14 false = [[12], [13], [0, 6], [1, 9]] := rfl
  have hn0_14 : isNormCNF [[12], [13], [0, 6], [1, 9]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 9], [12, 14], [13, 14], [6, 9, 12, 13]] 14 true = [[0, 6], [1, 9], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 9], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3157)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3167) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3157) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3157)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3158)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km2_d2 hn hn0_1 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3167) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3158) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3158)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km3 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3160) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3167)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3162) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3167)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km5 hn hn1_13 hr1_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3170 rfl (le_of_ble rfl) s_K5_p_3164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3164) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3170 rfl (le_of_ble rfl) s_K5_p_3164) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3167)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3166) (fg_km5 hn hn0_14 hr1_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3173 rfl (le_of_ble rfl) s_K5_p_3166) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3167)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3175 : FcLB (evalCNF [[0, 6], [1, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3174

theorem s_K5_p_3176 : FcLB (evalCNF [[3, 14], [1, 9, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3029

theorem s_K5_p_3177 : FcLB (evalCNF [[6], [3, 14], [1, 9, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3176

theorem s_K5_p_3178 : FcLB (evalCNF [[3, 14], [9, 11], [6, 9, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3152

theorem s_K5_p_3179 : FcLB (evalCNF [[3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3178

theorem s_K5_p_3180 : FcLB (evalCNF [[3, 14], [9, 13], [1, 9, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1531

theorem s_K5_p_3181 : FcLB (evalCNF [[0], [3, 14], [9, 13], [1, 9, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3180

theorem s_K5_p_3182 : FcLB (evalCNF [[0, 6], [3, 14], [9, 11], [6, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3178

theorem s_K5_p_3183 : FcLB (evalCNF [[0, 6], [3, 14], [6, 9, 13], [11, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3184 : FcLB (evalCNF [[1, 9], [13, 14], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3185 : FcLB (evalCNF [[0, 6], [13, 14], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3186 : FcLB (evalCNF [[6], [1, 9], [13, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3168

theorem s_K5_p_3187 : FcLB (evalCNF [[0, 6], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1902

theorem s_K5_p_3188 : FcLB (evalCNF [[9], [0, 6], [13, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3187

theorem s_K5_p_3189 : FcLB (evalCNF [[6], [9], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_352

theorem s_K5_p_3190 : FcLB (evalCNF [[0, 6], [1, 9], [13, 14], [6, 9, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_3184 s_K5_p_3185 s_K5_p_3186 s_K5_p_3188 s_K5_p_3189

theorem s_K5_p_3191 : FcLB (evalCNF [[0, 6], [1, 9], [3, 14], [13, 14], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3190

theorem s_K5_p_3192 : FcLB (evalCNF [[0, 6], [1, 9, 11], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3163

theorem s_K5_p_3193 : FcLB (evalCNF [[14], [0, 6], [1, 9, 11], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3192

theorem s_K5_p_3194 : FcLB (evalCNF [[0, 6], [1, 9, 11], [6, 9, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3153

theorem s_K5_p_3195 : FcLB (evalCNF [[11, 13], [1, 9, 11], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_950

theorem s_K5_p_3196 : FcLB (evalCNF [[0, 6], [11, 13], [1, 9, 11], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3195

theorem s_K5_p_3197 : FcLB (evalCNF [[3], [0, 6], [11, 13], [1, 9, 11], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3196

theorem s_K5_p_3198 : FcLB (evalCNF [[3, 14], [9, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3199 : FcLB (evalCNF [[6], [3, 14], [9, 11], [11, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3198

theorem s_K5_p_3200 : FcLB (evalCNF [[3, 14], [6, 9], [9, 11], [11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3201 : FcLB (evalCNF [[0, 6], [3, 14], [6, 9], [9, 11], [11, 14]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3199 s_K5_p_3200

theorem s_K5_p_3202 : FcLB (evalCNF [[0, 6], [3, 14], [6, 9], [11, 14], [1, 9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3201

theorem s_K5_p_3203 : FcLB (evalCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 0 false = [[6], [3, 14], [1, 9, 11], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [3, 14], [1, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 0 true = [[3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 1 false = [[0, 6], [3, 14], [9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [3, 14], [9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 1 true = [[0, 6], [3, 14], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 14], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 3 false = [[14], [0, 6], [1, 9, 11], [6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [0, 6], [1, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 3 true = [[0, 6], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 6 false = [[0], [3, 14], [9, 13], [1, 9, 11], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [3, 14], [9, 13], [1, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 6 true = [[3, 14], [1, 9, 11], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [1, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 9 false = [[0, 6], [1, 11], [3, 14], [6, 13], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [1, 11], [3, 14], [6, 13], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 9 true = [[0, 6], [3, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 11 false = [[0, 6], [1, 9], [3, 14], [13, 14], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [1, 9], [3, 14], [13, 14], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 11 true = [[0, 6], [3, 14], [6, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 14], [6, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 13 false = [[0, 6], [3, 14], [6, 9], [11, 14], [1, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [3, 14], [6, 9], [11, 14], [1, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 13 true = [[0, 6], [3, 14], [1, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [3, 14], [1, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 14 false = [[3], [0, 6], [11, 13], [1, 9, 11], [6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [0, 6], [11, 13], [1, 9, 11], [6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] 14 true = [[0, 6], [1, 9, 11], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 9, 11], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3179)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3177) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3179) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3179)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3183) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3183) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3183) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3183) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3183) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3182) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3183) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3183)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3194) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3194) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3194) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3194) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3194)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3193) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3197) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3194) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3194)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3202) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3181)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3181) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3197) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3181)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3202) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3058) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3197) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3058)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3202) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3197) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3191)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3202) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3202) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3197) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3202)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3204 : FcLB (evalCNF [[9, 11], [11, 14], [12, 14], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3205 : FcLB (evalCNF [[9, 11], [11, 14], [6, 9, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_148

theorem s_K5_p_3206 : FcLB (evalCNF [[9, 11], [11, 14], [3, 12, 14], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3204 s_K5_p_3205

theorem s_K5_p_3207 : FcLB (evalCNF [[11, 14], [1, 9, 11], [3, 12, 14], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3206

theorem s_K5_p_3208 : FcLB (evalCNF [[0, 6], [11, 14], [1, 9, 11], [3, 12, 14], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3207

theorem s_K5_p_3209 : FcLB (evalCNF [[3, 12], [9, 11], [11, 13], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_951

theorem s_K5_p_3210 : FcLB (evalCNF [[0, 6], [9, 11], [11, 13], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_951

theorem s_K5_p_3211 : FcLB (evalCNF [[0], [3, 12], [9, 11], [11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1556

theorem s_K5_p_3212 : FcLB (evalCNF [[11], [0, 6], [3, 12], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3038

theorem s_K5_p_3213 : FcLB (evalCNF [[0, 6], [3, 12], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3214 : FcLB (evalCNF [[0, 6], [3, 12], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3213

theorem s_K5_p_3215 : FcLB (evalCNF [[0, 6], [9, 11], [11, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_950

theorem s_K5_p_3216 : FcLB (evalCNF [[3], [0, 6], [9, 11], [11, 13], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3215

theorem s_K5_p_3217 : FcLB (evalCNF [[11], [0, 6], [3, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3213

theorem s_K5_p_3218 : FcLB (evalCNF [[0], [3, 12], [11, 13]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3062

theorem s_K5_p_3219 : FcLB (evalCNF [[0, 6], [3, 12], [11, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3218

theorem s_K5_p_3220 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_K5_p_3221 : FcLB (evalCNF [[3, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3220

theorem s_K5_p_3222 : FcLB (evalCNF [[0], [3, 12]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3221

theorem s_K5_p_3223 : FcLB (evalCNF [[0, 6], [3, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3222

theorem s_K5_p_3224 : FcLB (evalCNF [[13], [0, 6], [3, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3223

theorem s_K5_p_3225 : FcLB (evalCNF [[9], [13], [0, 6], [3, 12]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3224

theorem s_K5_p_3226 : FcLB (evalCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 0 false = [[6], [3, 12], [9, 11], [11, 13]] := rfl
  have hn0_0 : isNormCNF [[6], [3, 12], [9, 11], [11, 13]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 0 true = [[3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 3 false = [[12], [0, 6], [9, 11], [11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [0, 6], [9, 11], [11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 3 true = [[0, 6], [9, 11], [11, 13], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [9, 11], [11, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 6 false = [[0], [3, 12], [9, 11], [11, 13], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0], [3, 12], [9, 11], [11, 13], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 6 true = [[3, 12], [9, 11], [11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [9, 11], [11, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 9 false = [[11], [0, 6], [3, 12], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[11], [0, 6], [3, 12], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 9 true = [[0, 6], [3, 12], [11, 13]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 12], [11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 11 false = [[9], [13], [0, 6], [3, 12]] := rfl
  have hn0_11 : isNormCNF [[9], [13], [0, 6], [3, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 11 true = [[0, 6], [3, 12], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 12 false = [[3], [0, 6], [9, 11], [11, 13], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [0, 6], [9, 11], [11, 13], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 12 true = [[0, 6], [9, 11], [11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [9, 11], [11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 13 false = [[11], [0, 6], [3, 12], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[11], [0, 6], [3, 12], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [3, 12], [9, 11], [11, 13], [6, 9, 12, 13]] 13 true = [[0, 6], [3, 12], [9, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [3, 12], [9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 3, 6, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3209)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3214) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3209)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3217) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3209) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3209)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3210)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3214) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3217) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3210) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3210)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km3 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3211) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3217) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3211)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km5 hn hn0_11 hr1_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3219 rfl (le_of_ble rfl) s_K5_p_3212) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3212) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3217) (fg_km5 hn hn1_13 hr1_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3219 rfl (le_of_ble rfl) s_K5_p_3212)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3214) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3217) (fg_km5 hn hn1_13 hr0_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3225 rfl (le_of_ble rfl) s_K5_p_3214) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3214) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3214)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3216) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3217) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3216)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3227 : FcLB (evalCNF [[0, 6], [3, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3226

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3228 : FcLB (evalCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 0 false = [[6], [1, 9, 11], [3, 12, 14], [11, 13, 14]] := rfl
  have hn0_0 : isNormCNF [[6], [1, 9, 11], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 0 true = [[1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hr0_1 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 1 false = [[0, 6], [9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[0, 6], [9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 1 true = [[0, 6], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 3 false = [[0, 6], [12, 14], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[0, 6], [12, 14], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 3 true = [[0, 6], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6], [1, 9, 11], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 6 false = [[0], [1, 9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0], [1, 9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 6 true = [[1, 9, 11], [3, 12, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 11], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 9 false = [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 9 true = [[0, 6], [3, 12, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6], [3, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 11 false = [[0, 6], [1, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[0, 6], [1, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 11 true = [[0, 6], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 12 false = [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6], [3, 14], [1, 9, 11], [6, 9, 13], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 12 true = [[0, 6], [1, 9, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6], [1, 9, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 13 false = [[0, 6], [11, 14], [1, 9, 11], [3, 12, 14], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[0, 6], [11, 14], [1, 9, 11], [3, 12, 14], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 13 true = [[0, 6], [1, 9, 11], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6], [1, 9, 11], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 14 false = [[0, 6], [3, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6], [3, 12], [11, 13], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6], [1, 9, 11], [3, 12, 14], [11, 13, 14], [6, 9, 12, 13]] 14 true = [[0, 6], [1, 9, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6], [1, 9, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km3 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3149)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3149) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3149)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3146) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3148) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3148)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3151) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3155) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1480)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1480) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1480)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3075)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3175)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3203) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3203)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3208) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3227)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3229 : FcLB (evalCNF [[0, 6], [1, 9, 11], [3, 12, 14], [4, 11, 13, 14], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3228

theorem s_K5_p_3230 : FcLB (evalCNF [[0, 6], [9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2986

theorem s_K5_p_3231 : FcLB (evalCNF [[4, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3081

theorem s_K5_p_3232 : FcLB (evalCNF [[0, 6], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3231

theorem s_K5_p_3233 : FcLB (evalCNF [[1, 9, 10], [4, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2986

theorem s_K5_p_3234 : FcLB (evalCNF [[13, 14], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1594

theorem s_K5_p_3235 : FcLB (evalCNF [[0, 6], [13, 14], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3234

theorem s_K5_p_3236 : FcLB (evalCNF [[9, 10], [6, 9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_3237 : FcLB (evalCNF [[1, 9, 10], [6, 9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3236

theorem s_K5_p_3238 : FcLB (evalCNF [[1, 9, 10], [10, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3237

theorem s_K5_p_3239 : FcLB (evalCNF [[0, 6], [1, 9, 10], [10, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3238

theorem s_K5_p_3240 : FcLB (evalCNF [[0, 6], [1, 9], [12, 14], [4, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3174

theorem s_K5_p_3241 : FcLB (evalCNF [[9, 10], [10, 14], [13, 14], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3242 : FcLB (evalCNF [[9, 10], [10, 14], [6, 9, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_103

theorem s_K5_p_3243 : FcLB (evalCNF [[9, 10], [10, 14], [4, 13, 14], [6, 9, 13]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3241 s_K5_p_3242

theorem s_K5_p_3244 : FcLB (evalCNF [[10, 14], [1, 9, 10], [4, 13, 14], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3243

theorem s_K5_p_3245 : FcLB (evalCNF [[0, 6], [10, 14], [1, 9, 10], [4, 13, 14], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3244

theorem s_K5_p_3246 : FcLB (evalCNF [[4, 14], [1, 9, 10], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3077

theorem s_K5_p_3247 : FcLB (evalCNF [[6], [4, 14], [1, 9, 10], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3246

theorem s_K5_p_3248 : FcLB (evalCNF [[4, 14], [9, 10], [6, 9, 12], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3236

theorem s_K5_p_3249 : FcLB (evalCNF [[4, 14], [1, 9, 10], [6, 9, 12], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3248

end FcKernel.Certs
