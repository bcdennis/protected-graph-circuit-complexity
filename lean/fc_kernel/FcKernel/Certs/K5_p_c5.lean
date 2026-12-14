import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4

namespace FcKernel.Certs

theorem s_K5_p_1250 : FcLB (evalCNF [[7, 14], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1249

theorem s_K5_p_1251 : FcLB (evalCNF [[6, 7, 8], [6, 9, 12], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1221

theorem s_K5_p_1252 : FcLB (evalCNF [[7, 12], [6, 7, 8], [8, 11, 13], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1233

theorem s_K5_p_1253 : FcLB (evalCNF [[6, 7, 8], [7, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_883

theorem s_K5_p_1254 : FcLB (evalCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 6 false = [[7, 8], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 6 true = [[7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 7 false = [[6, 8], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 7 true = [[6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 8 false = [[6, 7], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 8 true = [[7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 9 false = [[6, 7, 8], [6, 12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[6, 7, 8], [6, 12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 9 true = [[6, 7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 11 false = [[6, 7, 8], [7, 12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[6, 7, 8], [7, 12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 11 true = [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 12 false = [[7, 14], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[7, 14], [6, 7, 8], [6, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 12 true = [[6, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 13 false = [[6, 7, 8], [6, 9, 12], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 7, 8], [6, 9, 12], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 13 true = [[6, 7, 8], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 14 false = [[7, 12], [6, 7, 8], [8, 11, 13], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 12], [6, 7, 8], [8, 11, 13], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 14 true = [[6, 7, 8], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7, 8], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_1197) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1243)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1243) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1243)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1245) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_K5_p_1247) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1246)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1246) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1246)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1253) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1253)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1253) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1253) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1253) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1253)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1248) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1248)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1248) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1248) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1251) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1250)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1250) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1250)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1251) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1251) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1252) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1251)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1255 : FcLB (evalCNF [[1, 9, 11], [6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1241 s_K5_p_1254

theorem s_K5_p_1256 : FcLB (evalCNF [[1, 9, 11], [7, 12, 14], [0, 6, 7, 8], [6, 9, 12, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1255

theorem s_K5_p_1257 : FcLB (evalCNF [[9, 10], [6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_756

theorem s_K5_p_1258 : FcLB (evalCNF [[7, 8], [8, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1242

theorem s_K5_p_1259 : FcLB (evalCNF [[6, 8], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1181

theorem s_K5_p_1260 : FcLB (evalCNF [[6, 7], [13, 14], [6, 12, 13], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1194

theorem s_K5_p_1261 : FcLB (evalCNF [[6, 7], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1260

theorem s_K5_p_1262 : FcLB (evalCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_208

theorem s_K5_p_1263 : FcLB (evalCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1211

theorem s_K5_p_1264 : FcLB (evalCNF [[8, 14], [6, 7, 8], [6, 9, 12], [7, 12, 14]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1220 s_K5_p_884

theorem s_K5_p_1265 : FcLB (evalCNF [[8, 14], [6, 7, 8], [6, 9, 12], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1264

theorem s_K5_p_1266 : FcLB (evalCNF [[8, 13], [6, 7, 8], [6, 12, 13], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1232 s_K5_p_965

theorem s_K5_p_1267 : FcLB (evalCNF [[8, 13], [6, 7, 8], [7, 10, 12], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1266

theorem s_K5_p_1268 : FcLB (evalCNF [[6, 7, 8], [8, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_206

theorem s_K5_p_1269 : FcLB (evalCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 6 false = [[7, 8], [8, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 6 true = [[8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 7 false = [[6, 8], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 7 true = [[8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 8 false = [[6, 7], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 8 true = [[6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 9 false = [[6, 7, 8], [6, 12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[6, 7, 8], [6, 12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 9 true = [[6, 7, 8], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 7, 8], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 10 false = [[6, 7, 8], [7, 12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[6, 7, 8], [7, 12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 10 true = [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 12 false = [[6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 12 true = [[6, 7, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 13 false = [[8, 14], [6, 7, 8], [6, 9, 12], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[8, 14], [6, 7, 8], [6, 9, 12], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 13 true = [[6, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 14 false = [[8, 13], [6, 7, 8], [7, 10, 12], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[8, 13], [6, 7, 8], [7, 10, 12], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 14 true = [[6, 7, 8], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7, 8], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1258)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1258)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_1199) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1258)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1258)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1265) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1258)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1258) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1258)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_K5_p_1247) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1265) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1259)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1259) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1259)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km4 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1265) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1261) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1268) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1268)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1268) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1268) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1268) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1268)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1262) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1262) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_K5_p_1247) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1262) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1265) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1263) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1263)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1265) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1265) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1267) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1265)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1270 : FcLB (evalCNF [[1, 9, 10], [6, 7, 8], [8, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1257 s_K5_p_1269

theorem s_K5_p_1271 : FcLB (evalCNF [[1, 9, 10], [8, 13, 14], [0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1270

theorem s_K5_p_1272 : FcLB (evalCNF [[6, 7, 8], [6, 9, 13], [7, 10, 14], [1, 9, 10, 11], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_234

theorem s_K5_p_1273 : FcLB (evalCNF [[6, 9, 13], [7, 10, 14], [0, 6, 7, 8], [1, 9, 10, 11], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1272

theorem s_K5_p_1274 : FcLB (evalCNF [[6, 7, 8], [6, 9, 12], [8, 11, 14], [1, 9, 10, 11], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_901

theorem s_K5_p_1275 : FcLB (evalCNF [[6, 9, 12], [8, 11, 14], [0, 6, 7, 8], [1, 9, 10, 11], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1274

theorem s_K5_p_1276 : FcLB (evalCNF [[6, 7, 8], [7, 10, 12], [8, 11, 13], [1, 9, 10, 11], [6, 9, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_983

theorem s_K5_p_1277 : FcLB (evalCNF [[7, 10, 12], [8, 11, 13], [0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1276

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1278 : FcLB (evalCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 0 false = [[6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 0 true = [[1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 1 false = [[9, 10, 11], [0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9, 10, 11], [0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 1 true = [[0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 6 false = [[0, 7, 8], [9, 12, 13], [1, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 7, 8], [9, 12, 13], [1, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 6 true = [[1, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 false = [[0, 6, 8], [10, 12, 14], [1, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 6, 8], [10, 12, 14], [1, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 true = [[1, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[0, 6, 7], [11, 13, 14], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 6, 7], [11, 13, 14], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 9 false = [[1, 10, 11], [6, 12, 13], [0, 6, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 10, 11], [6, 12, 13], [0, 6, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 9 true = [[0, 6, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[1, 9, 11], [7, 12, 14], [0, 6, 7, 8], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 9, 11], [7, 12, 14], [0, 6, 7, 8], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[0, 6, 7, 8], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 7, 8], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[1, 9, 10], [8, 13, 14], [0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 9, 10], [8, 13, 14], [0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[6, 9, 13], [7, 10, 14], [0, 6, 7, 8], [1, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 9, 13], [7, 10, 14], [0, 6, 7, 8], [1, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[0, 6, 7, 8], [1, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 7, 8], [1, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[6, 9, 12], [8, 11, 14], [0, 6, 7, 8], [1, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 9, 12], [8, 11, 14], [0, 6, 7, 8], [1, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[0, 6, 7, 8], [1, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 7, 8], [1, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[7, 10, 12], [8, 11, 13], [0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 10, 12], [8, 11, 13], [0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 6, 7, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1096) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1115) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1115)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1237)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1150) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1237) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1237)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1118)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1118) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1118)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1134) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1134)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1149) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1149)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1240)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1240) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1240)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1256)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1256) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1256)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1271)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1271) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1271)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1273)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1273) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1273)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1275) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1277) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1275)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1279 : FcLB (evalCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1278

theorem s_K5_p_1280 : FcLB (evalCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1279

theorem s_K5_p_1281 : FcLB (evalCNF [[0, 6, 7, 8], [1, 9, 10, 11], [7, 10, 12, 14], [2, 6, 9, 12, 13], [4, 8, 11, 13, 14]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1279

theorem s_K5_p_1282 : FcLB (evalCNF [[0, 6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1278

theorem s_K5_p_1283 : FcLB (evalCNF [[0, 6, 7, 8], [1, 9, 10, 11], [8, 11, 13, 14], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1282

theorem s_K5_p_1284 : FcLB (evalCNF [[7, 8], [9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1116

theorem s_K5_p_1285 : FcLB (evalCNF [[7, 8], [9, 10, 11], [9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1284

theorem s_K5_p_1286 : FcLB (evalCNF [[7, 8], [9, 10, 11], [2, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1285

theorem s_K5_p_1287 : FcLB (evalCNF [[7, 8], [1, 9, 10, 11], [2, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1286

theorem s_K5_p_1288 : FcLB (evalCNF [[9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1075

theorem s_K5_p_1289 : FcLB (evalCNF [[9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1077

theorem s_K5_p_1290 : FcLB (evalCNF [[3, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1103

theorem s_K5_p_1291 : FcLB (evalCNF [[9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1107

theorem s_K5_p_1292 : FcLB (evalCNF [[9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1109

theorem s_K5_p_1293 : FcLB (evalCNF [[10, 11], [12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1111

theorem s_K5_p_1294 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 3 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_3 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 3 true = [[9, 10, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[9, 10, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 9 false = [[10, 11], [12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 9 true = [[3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [8, 13, 14], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [3, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [8, 11, 14], [9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[3, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[9, 10, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [3, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1292) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1292)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1293) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1292) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1288)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1288) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1288)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1292) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1291)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1291) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1291)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1292) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1289)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1289) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1289)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1292) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1292) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1290) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1292)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1295 : FcLB (evalCNF [[9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1294

theorem s_K5_p_1296 : FcLB (evalCNF [[0, 8], [9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1295

theorem s_K5_p_1297 : FcLB (evalCNF [[1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1295

theorem s_K5_p_1298 : FcLB (evalCNF [[9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1294

theorem s_K5_p_1299 : FcLB (evalCNF [[0, 8], [9, 12, 13], [1, 9, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1298

theorem s_K5_p_1300 : FcLB (evalCNF [[10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1021 s_K5_p_441

theorem s_K5_p_1301 : FcLB (evalCNF [[10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1300

theorem s_K5_p_1302 : FcLB (evalCNF [[10, 14], [2, 9, 13], [9, 10, 11], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1054 s_K5_p_76

theorem s_K5_p_1303 : FcLB (evalCNF [[10, 14], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1302

theorem s_K5_p_1304 : FcLB (evalCNF [[2, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1109

theorem s_K5_p_1305 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1071

theorem s_K5_p_1306 : FcLB (evalCNF [[2, 9, 12], [9, 10, 11], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_824

theorem s_K5_p_1307 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1306

theorem s_K5_p_1308 : FcLB (evalCNF [[9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1107

theorem s_K5_p_1309 : FcLB (evalCNF [[10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1103

theorem s_K5_p_1310 : FcLB (evalCNF [[9, 11], [12, 14], [2, 9, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1130

theorem s_K5_p_1311 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 2 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_2 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 2 true = [[9, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[9, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 8 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 8 true = [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 9 false = [[10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 9 true = [[10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 10 false = [[9, 11], [12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 10 true = [[2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 11 false = [[9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [8, 13, 14], [10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 11 true = [[10, 12, 14], [2, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[10, 12, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 12 false = [[10, 14], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[10, 14], [2, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 12 true = [[9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 13 false = [[2, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 13 true = [[9, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 14 false = [[10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[10, 12], [8, 11, 13], [9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [10, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]] 14 true = [[9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [2, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1120)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1307)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1307) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1301)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1301) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1301)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1310) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1308)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1308) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1308)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1304) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1303)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1303) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1303)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1304) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1304) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1309) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1304)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1312 : FcLB (evalCNF [[10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1311

theorem s_K5_p_1313 : FcLB (evalCNF [[0, 8], [10, 12, 14], [1, 9, 10, 11], [2, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1312

theorem s_K5_p_1314 : FcLB (evalCNF [[3, 10, 14], [9, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_76

theorem s_K5_p_1315 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1314

theorem s_K5_p_1316 : FcLB (evalCNF [[10, 11], [2, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1300

theorem s_K5_p_1317 : FcLB (evalCNF [[2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1077

theorem s_K5_p_1318 : FcLB (evalCNF [[11, 14], [2, 9, 12], [9, 10, 11], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1061 s_K5_p_838

theorem s_K5_p_1319 : FcLB (evalCNF [[11, 14], [2, 9, 12], [9, 10, 11], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1318

theorem s_K5_p_1320 : FcLB (evalCNF [[2, 9, 13], [9, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10

theorem s_K5_p_1321 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1320

theorem s_K5_p_1322 : FcLB (evalCNF [[9, 11], [3, 12, 14], [11, 13, 14], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1075

theorem s_K5_p_1323 : FcLB (evalCNF [[11, 13], [3, 10, 12], [9, 10, 11], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1070 s_K5_p_905

theorem s_K5_p_1324 : FcLB (evalCNF [[11, 13], [3, 10, 12], [9, 10, 11], [2, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1323

theorem s_K5_p_1325 : FcLB (evalCNF [[9, 10], [13, 14], [9, 12, 13], [3, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1045

theorem s_K5_p_1326 : FcLB (evalCNF [[9, 10], [13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1325

theorem s_K5_p_1327 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 2 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hr1_2 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 2 true = [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[9, 10, 11], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_3 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 3 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 3 true = [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 9 false = [[10, 11], [2, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [2, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 9 true = [[11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 10 false = [[9, 11], [3, 12, 14], [11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [3, 12, 14], [11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 10 true = [[11, 13, 14], [2, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 13, 14], [2, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 11 false = [[9, 10], [13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 11 true = [[2, 9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 12 false = [[2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 12 true = [[9, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 13 false = [[11, 14], [2, 9, 12], [9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[11, 14], [2, 9, 12], [9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 13 true = [[9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 14 false = [[11, 13], [3, 10, 12], [9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [3, 10, 12], [9, 10, 11], [2, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14]] 14 true = [[9, 10, 11], [2, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [2, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [2, 3, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_1315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1315)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1317)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1315) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1315)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1317)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1321)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1305) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1321) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1319) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1316)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1316) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1316)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1319) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1322)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1322) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1322)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1317)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1319) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1319)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1326) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1319) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1317)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1317) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1317)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1319) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1319) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1324) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1319)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1328 : FcLB (evalCNF [[11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1327

theorem s_K5_p_1329 : FcLB (evalCNF [[0], [11, 13, 14], [1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1328

theorem s_K5_p_1330 : FcLB (evalCNF [[0, 8], [10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1301

theorem s_K5_p_1331 : FcLB (evalCNF [[2, 12, 13], [8, 13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_481

theorem s_K5_p_1332 : FcLB (evalCNF [[2, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1331

theorem s_K5_p_1333 : FcLB (evalCNF [[0, 8], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1332

theorem s_K5_p_1334 : FcLB (evalCNF [[1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1301

theorem s_K5_p_1335 : FcLB (evalCNF [[12, 13], [1, 10, 11], [10, 12, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1021 s_K5_p_478

theorem s_K5_p_1336 : FcLB (evalCNF [[12, 13], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1335

theorem s_K5_p_1337 : FcLB (evalCNF [[0, 8], [12, 13], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1336

theorem s_K5_p_1338 : FcLB (evalCNF [[1, 10, 11], [8, 11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_446

theorem s_K5_p_1339 : FcLB (evalCNF [[1, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1338

theorem s_K5_p_1340 : FcLB (evalCNF [[0, 8], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1339

theorem s_K5_p_1341 : FcLB (evalCNF [[1, 10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1300

theorem s_K5_p_1342 : FcLB (evalCNF [[0], [1, 10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1341

theorem s_K5_p_1343 : FcLB (evalCNF [[1, 11], [12, 13], [12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_290

theorem s_K5_p_1344 : FcLB (evalCNF [[0, 8], [12, 13], [12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_290

theorem s_K5_p_1345 : FcLB (evalCNF [[1, 11], [12, 13], [12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_1346 : FcLB (evalCNF [[0], [1, 11], [12, 13], [12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1345

theorem s_K5_p_1347 : FcLB (evalCNF [[0, 8], [12, 13], [12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_1348 : FcLB (evalCNF [[1], [0, 8], [12, 13], [12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1347

theorem s_K5_p_1349 : FcLB (evalCNF [[0, 8], [1, 11], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1350 : FcLB (evalCNF [[0, 8], [1, 11], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1349

theorem s_K5_p_1351 : FcLB (evalCNF [[0, 8], [1, 11], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1352 : FcLB (evalCNF [[12], [0, 8], [1, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1351

theorem s_K5_p_1353 : FcLB (evalCNF [[12], [0, 8], [1, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1349

theorem s_K5_p_1354 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_K5_p_1355 : FcLB (evalCNF [[1, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1354

theorem s_K5_p_1356 : FcLB (evalCNF [[0], [1, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1355

theorem s_K5_p_1357 : FcLB (evalCNF [[0, 8], [1, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1356

theorem s_K5_p_1358 : FcLB (evalCNF [[14], [0, 8], [1, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1357

theorem s_K5_p_1359 : FcLB (evalCNF [[13], [14], [0, 8], [1, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1358

theorem s_K5_p_1360 : FcLB (evalCNF [[1], [12, 14]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_280

theorem s_K5_p_1361 : FcLB (evalCNF [[1, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1360

theorem s_K5_p_1362 : FcLB (evalCNF [[0], [1, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1361

theorem s_K5_p_1363 : FcLB (evalCNF [[0, 8], [1, 11], [12, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1362

theorem s_K5_p_1364 : FcLB (evalCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 0 false = [[8], [1, 11], [12, 13], [12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 11], [12, 13], [12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 0 true = [[1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 1 false = [[11], [0, 8], [12, 13], [12, 14]] := rfl
  have hn0_1 : isNormCNF [[11], [0, 8], [12, 13], [12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 1 true = [[0, 8], [12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 8 false = [[0], [1, 11], [12, 13], [12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 11], [12, 13], [12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 8 true = [[1, 11], [12, 13], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [12, 13], [12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 11 false = [[1], [0, 8], [12, 13], [12, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [0, 8], [12, 13], [12, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 11 true = [[0, 8], [12, 13], [12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [12, 13], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 12 false = [[13], [14], [0, 8], [1, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [14], [0, 8], [1, 11]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 12 true = [[0, 8], [1, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 13 false = [[12], [0, 8], [1, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [0, 8], [1, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 13 true = [[0, 8], [1, 11], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 11], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 14 false = [[12], [0, 8], [1, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [0, 8], [1, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 11], [12, 13], [12, 14], [8, 11, 13, 14]] 14 true = [[0, 8], [1, 11], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 11], [12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1343)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1350) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1343)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1353) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1343) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1343)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1344)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1344)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1350) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1344)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1344)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1353) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1344) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1344)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1346)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1346) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1353) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1346)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1350)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1348) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1353) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1348)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1359 rfl (le_of_ble rfl) s_K5_p_1350) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1350) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1350)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1353) (fg_km5 hn hn1_14 hr0_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1359 rfl (le_of_ble rfl) s_K5_p_1350) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1350) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1350)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1352) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1353) (fg_km5 hn hn1_14 hr1_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1363 rfl (le_of_ble rfl) s_K5_p_1352)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1365 : FcLB (evalCNF [[0, 8], [1, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1364

theorem s_K5_p_1366 : FcLB (evalCNF [[1, 10], [2, 12], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1367 : FcLB (evalCNF [[1, 10], [2, 12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1366

theorem s_K5_p_1368 : FcLB (evalCNF [[8], [1, 10], [2, 12, 13], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1367

theorem s_K5_p_1369 : FcLB (evalCNF [[1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1331

theorem s_K5_p_1370 : FcLB (evalCNF [[13, 14], [2, 12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_1371 : FcLB (evalCNF [[1, 10], [13, 14], [2, 12, 13], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1370

theorem s_K5_p_1372 : FcLB (evalCNF [[0], [1, 10], [13, 14], [2, 12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1371

theorem s_K5_p_1373 : FcLB (evalCNF [[0, 8], [2, 13], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1374 : FcLB (evalCNF [[0, 8], [2, 12, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1373

theorem s_K5_p_1375 : FcLB (evalCNF [[10], [0, 8], [2, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1374

theorem s_K5_p_1376 : FcLB (evalCNF [[0, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1331

theorem s_K5_p_1377 : FcLB (evalCNF [[12, 14], [2, 12, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_1378 : FcLB (evalCNF [[0, 8], [12, 14], [2, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1377

theorem s_K5_p_1379 : FcLB (evalCNF [[1], [0, 8], [12, 14], [2, 12, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1378

theorem s_K5_p_1380 : FcLB (evalCNF [[1, 10], [12, 13], [8, 13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_481

theorem s_K5_p_1381 : FcLB (evalCNF [[0, 8], [1, 10], [12, 13], [8, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1380

theorem s_K5_p_1382 : FcLB (evalCNF [[0, 8], [1, 10], [8, 13, 14], [10, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1383 : FcLB (evalCNF [[2, 13], [10, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1384 : FcLB (evalCNF [[0, 8], [10, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1385 : FcLB (evalCNF [[2], [10, 14]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_73

theorem s_K5_p_1386 : FcLB (evalCNF [[2, 13], [10, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1385

theorem s_K5_p_1387 : FcLB (evalCNF [[8], [2, 13], [10, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1386

theorem s_K5_p_1388 : FcLB (evalCNF [[0], [10, 14]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_73

theorem s_K5_p_1389 : FcLB (evalCNF [[0, 8], [10, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1388

theorem s_K5_p_1390 : FcLB (evalCNF [[13], [0, 8], [10, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1389

theorem s_K5_p_1391 : FcLB (evalCNF [[8], [13], [10, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_532

theorem s_K5_p_1392 : FcLB (evalCNF [[0, 8], [2, 13], [10, 14], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1383 s_K5_p_1384 s_K5_p_1387 s_K5_p_1390 s_K5_p_1391

theorem s_K5_p_1393 : FcLB (evalCNF [[0, 8], [1, 10], [2, 13], [10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1392

theorem s_K5_p_1394 : FcLB (evalCNF [[2, 12], [8, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1395 : FcLB (evalCNF [[1, 10], [8, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1396 : FcLB (evalCNF [[2], [8, 14]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_20

theorem s_K5_p_1397 : FcLB (evalCNF [[2, 12], [8, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1396

theorem s_K5_p_1398 : FcLB (evalCNF [[10], [2, 12], [8, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1397

theorem s_K5_p_1399 : FcLB (evalCNF [[1], [8, 14]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_20

theorem s_K5_p_1400 : FcLB (evalCNF [[1, 10], [8, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1399

theorem s_K5_p_1401 : FcLB (evalCNF [[12], [1, 10], [8, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1400

theorem s_K5_p_1402 : FcLB (evalCNF [[10], [12], [8, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_316

theorem s_K5_p_1403 : FcLB (evalCNF [[1, 10], [2, 12], [8, 14], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1394 s_K5_p_1395 s_K5_p_1398 s_K5_p_1401 s_K5_p_1402

theorem s_K5_p_1404 : FcLB (evalCNF [[0, 8], [1, 10], [2, 12], [8, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1403

theorem s_K5_p_1405 : FcLB (evalCNF [[1, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1406 : FcLB (evalCNF [[8], [1, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1405

theorem s_K5_p_1407 : FcLB (evalCNF [[1, 10], [8, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1408 : FcLB (evalCNF [[0, 8], [1, 10], [8, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1406 s_K5_p_1407

theorem s_K5_p_1409 : FcLB (evalCNF [[0, 8], [1, 10], [8, 13], [10, 12], [2, 12, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1408

theorem s_K5_p_1410 : FcLB (evalCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 0 false = [[8], [1, 10], [2, 12, 13], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 10], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 0 true = [[1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 1 false = [[10], [0, 8], [2, 12, 13], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 8], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 1 true = [[0, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 2 false = [[0, 8], [1, 10], [12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 10], [12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 2 true = [[0, 8], [1, 10], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [1, 10], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 8 false = [[0], [1, 10], [13, 14], [2, 12, 13], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 10], [13, 14], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 8 true = [[1, 10], [2, 12, 13], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 10 false = [[1], [0, 8], [12, 14], [2, 12, 13], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [0, 8], [12, 14], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 10 true = [[0, 8], [2, 12, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 12, 13], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 12 false = [[0, 8], [1, 10], [2, 13], [10, 14], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [1, 10], [2, 13], [10, 14], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 12 true = [[0, 8], [1, 10], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 10], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 13 false = [[0, 8], [1, 10], [2, 12], [8, 14], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [1, 10], [2, 12], [8, 14], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 13 true = [[0, 8], [1, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 14 false = [[0, 8], [1, 10], [8, 13], [10, 12], [2, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [1, 10], [8, 13], [10, 12], [2, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] 14 true = [[0, 8], [1, 10], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 10], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1369)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1368) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1369) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1369)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1376) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1376) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1376) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_1376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1376) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1376) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1376)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1375) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1376) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1376)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1382) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1382) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1382)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1382) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1382) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1381) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1382) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1382)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1372)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1372) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1409) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1372)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1379)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1379) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1409) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1379)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1393)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1393) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1409) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1393)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1409) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1404)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1411 : FcLB (evalCNF [[2, 13], [10, 11], [10, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_83

theorem s_K5_p_1412 : FcLB (evalCNF [[0, 8], [10, 11], [10, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_83

theorem s_K5_p_1413 : FcLB (evalCNF [[2, 13], [10, 11], [10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_1414 : FcLB (evalCNF [[0], [2, 13], [10, 11], [10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1413

theorem s_K5_p_1415 : FcLB (evalCNF [[0, 8], [2, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1416 : FcLB (evalCNF [[0, 8], [2, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1415

theorem s_K5_p_1417 : FcLB (evalCNF [[10], [0, 8], [2, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1373

theorem s_K5_p_1418 : FcLB (evalCNF [[0, 8], [10, 11], [10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_1419 : FcLB (evalCNF [[2], [0, 8], [10, 11], [10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1418

theorem s_K5_p_1420 : FcLB (evalCNF [[10], [0, 8], [2, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1415

theorem s_K5_p_1421 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_K5_p_1422 : FcLB (evalCNF [[2, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1421

theorem s_K5_p_1423 : FcLB (evalCNF [[0], [2, 13]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1422

theorem s_K5_p_1424 : FcLB (evalCNF [[0, 8], [2, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1423

theorem s_K5_p_1425 : FcLB (evalCNF [[14], [0, 8], [2, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1424

theorem s_K5_p_1426 : FcLB (evalCNF [[11], [14], [0, 8], [2, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1425

theorem s_K5_p_1427 : FcLB (evalCNF [[0], [2, 13], [10, 14]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1386

theorem s_K5_p_1428 : FcLB (evalCNF [[0, 8], [2, 13], [10, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1427

theorem s_K5_p_1429 : FcLB (evalCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 0 false = [[8], [2, 13], [10, 11], [10, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [2, 13], [10, 11], [10, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 0 true = [[2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 2 false = [[13], [0, 8], [10, 11], [10, 14]] := rfl
  have hn0_2 : isNormCNF [[13], [0, 8], [10, 11], [10, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 2 true = [[0, 8], [10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [10, 11], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 8 false = [[0], [2, 13], [10, 11], [10, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [2, 13], [10, 11], [10, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 8 true = [[2, 13], [10, 11], [10, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [10, 11], [10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 10 false = [[11], [14], [0, 8], [2, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [14], [0, 8], [2, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 10 true = [[0, 8], [2, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 11 false = [[10], [0, 8], [2, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [0, 8], [2, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 11 true = [[0, 8], [2, 13], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 13], [10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 13 false = [[2], [0, 8], [10, 11], [10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [0, 8], [10, 11], [10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 13 true = [[0, 8], [10, 11], [10, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [10, 11], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 14 false = [[10], [0, 8], [2, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [0, 8], [2, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [2, 13], [10, 11], [10, 14], [8, 11, 13, 14]] 14 true = [[0, 8], [2, 13], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [2, 13], [10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1411)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1411)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1420) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1411) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1411)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1412)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_1412)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1420) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1412) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1412)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1416)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1414)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1414) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1420) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1414)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km5 hn hn1_11 hr0_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1426 rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1416)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1420) (fg_km5 hn hn1_14 hr0_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1426 rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1416) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1416)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1419)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1417) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1420) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1428 rfl (le_of_ble rfl) s_K5_p_1417)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1419) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1420) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1419)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1430 : FcLB (evalCNF [[0, 8], [2, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1429

theorem s_K5_p_1431 : FcLB (evalCNF [[2, 12], [1, 10, 11], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1366

theorem s_K5_p_1432 : FcLB (evalCNF [[8], [2, 12], [1, 10, 11], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1431

theorem s_K5_p_1433 : FcLB (evalCNF [[2, 12], [10, 11], [8, 11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_446

theorem s_K5_p_1434 : FcLB (evalCNF [[2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1433

theorem s_K5_p_1435 : FcLB (evalCNF [[2, 12], [10, 11], [11, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_445

theorem s_K5_p_1436 : FcLB (evalCNF [[2, 12], [11, 14], [1, 10, 11], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1435

theorem s_K5_p_1437 : FcLB (evalCNF [[0], [2, 12], [11, 14], [1, 10, 11], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1436

theorem s_K5_p_1438 : FcLB (evalCNF [[0, 8], [2, 12], [10, 11], [8, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1433

theorem s_K5_p_1439 : FcLB (evalCNF [[0, 8], [2, 12], [8, 11, 14], [10, 12, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1440 : FcLB (evalCNF [[1, 11], [12, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1441 : FcLB (evalCNF [[0, 8], [12, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1442 : FcLB (evalCNF [[8], [1, 11], [12, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1361

theorem s_K5_p_1443 : FcLB (evalCNF [[0], [12, 14]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_280

theorem s_K5_p_1444 : FcLB (evalCNF [[0, 8], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1443

theorem s_K5_p_1445 : FcLB (evalCNF [[11], [0, 8], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1444

theorem s_K5_p_1446 : FcLB (evalCNF [[8], [11], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_510

theorem s_K5_p_1447 : FcLB (evalCNF [[0, 8], [1, 11], [12, 14], [8, 11, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_1440 s_K5_p_1441 s_K5_p_1442 s_K5_p_1445 s_K5_p_1446

theorem s_K5_p_1448 : FcLB (evalCNF [[0, 8], [1, 11], [2, 12], [12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1447

theorem s_K5_p_1449 : FcLB (evalCNF [[0, 8], [1, 10, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1351

theorem s_K5_p_1450 : FcLB (evalCNF [[12], [0, 8], [1, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1449

theorem s_K5_p_1451 : FcLB (evalCNF [[0, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1338

theorem s_K5_p_1452 : FcLB (evalCNF [[10, 14], [1, 10, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_1453 : FcLB (evalCNF [[0, 8], [10, 14], [1, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1452

theorem s_K5_p_1454 : FcLB (evalCNF [[2], [0, 8], [10, 14], [1, 10, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1453

theorem s_K5_p_1455 : FcLB (evalCNF [[2, 12], [10, 11], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1456 : FcLB (evalCNF [[8], [2, 12], [10, 11], [10, 12]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1455

theorem s_K5_p_1457 : FcLB (evalCNF [[2, 12], [8, 11], [10, 11], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1458 : FcLB (evalCNF [[0, 8], [2, 12], [8, 11], [10, 11], [10, 12]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1456 s_K5_p_1457

theorem s_K5_p_1459 : FcLB (evalCNF [[0, 8], [2, 12], [8, 11], [10, 12], [1, 10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1458

theorem s_K5_p_1460 : FcLB (evalCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 0 false = [[8], [2, 12], [1, 10, 11], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [2, 12], [1, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 0 true = [[2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 1 false = [[0, 8], [2, 12], [10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [2, 12], [10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 1 true = [[0, 8], [2, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 2 false = [[12], [0, 8], [1, 10, 11], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 8], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 2 true = [[0, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 8 false = [[0], [2, 12], [11, 14], [1, 10, 11], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [2, 12], [11, 14], [1, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 8 true = [[2, 12], [1, 10, 11], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 12], [1, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 10 false = [[0, 8], [1, 11], [2, 12], [12, 14], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 11], [2, 12], [12, 14], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 10 true = [[0, 8], [2, 12], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 12], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 11 false = [[0, 8], [1, 10], [2, 12], [8, 14], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [1, 10], [2, 12], [8, 14], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 11 true = [[0, 8], [2, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 12 false = [[2], [0, 8], [10, 14], [1, 10, 11], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [0, 8], [10, 14], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 12 true = [[0, 8], [1, 10, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 14 false = [[0, 8], [2, 12], [8, 11], [10, 12], [1, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [2, 12], [8, 11], [10, 12], [1, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] 14 true = [[0, 8], [2, 12], [1, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [2, 12], [1, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1432) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1434) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1434)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1439) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1439) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1439) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1439) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1439) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1439)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1438) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1439) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1439)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1451) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1451) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1451) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1454) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1451) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_1451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1450) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1451) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1451)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1454) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1437)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1437) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1459) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1437)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1454) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1448) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1459) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1448)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1454) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1404) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1459) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1404)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1454) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1454) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1459) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1454)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1461 : FcLB (evalCNF [[10, 11], [10, 12], [12, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1462 : FcLB (evalCNF [[10, 11], [10, 12], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_455

theorem s_K5_p_1463 : FcLB (evalCNF [[10, 11], [10, 12], [2, 12, 13], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1461 s_K5_p_1462

theorem s_K5_p_1464 : FcLB (evalCNF [[10, 12], [1, 10, 11], [2, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1463

theorem s_K5_p_1465 : FcLB (evalCNF [[0, 8], [10, 12], [1, 10, 11], [2, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1464

set_option maxHeartbeats 4000000 in
theorem s_K5_p_1466 : FcLB (evalCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 0 false = [[8], [1, 10, 11], [2, 12, 13], [10, 12, 14]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 10, 11], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 0 true = [[1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr0_1 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 1 false = [[0, 8], [10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 1 true = [[0, 8], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 2 false = [[0, 8], [12, 13], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [12, 13], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 2 true = [[0, 8], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [1, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 8 false = [[0], [1, 10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0], [1, 10, 11], [2, 12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 8 true = [[1, 10, 11], [2, 12, 13], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10, 11], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 10 false = [[0, 8], [1, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 11], [12, 14], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 10 true = [[0, 8], [2, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [2, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 11 false = [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 8], [1, 10], [2, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 11 true = [[0, 8], [2, 12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [2, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 12 false = [[0, 8], [2, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 8], [2, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 12 true = [[0, 8], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 13 false = [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 13 true = [[0, 8], [1, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [1, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 14 false = [[0, 8], [10, 12], [1, 10, 11], [2, 12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 8], [10, 12], [1, 10, 11], [2, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [1, 10, 11], [2, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 14 true = [[0, 8], [1, 10, 11], [2, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km3 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km3 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km3 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km3 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1334)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1465) (fg_km3 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1334) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1334)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_1333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1333)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1330) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1333) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1333)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1340)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1337) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1340) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1340)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1342)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1342) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1465) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1342)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1365)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1365) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1465) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1365)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1410) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1465) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1410)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1430) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1465) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1430)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1465) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1460)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1467 : FcLB (evalCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1466

theorem s_K5_p_1468 : FcLB (evalCNF [[0, 8], [9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1288

theorem s_K5_p_1469 : FcLB (evalCNF [[3, 12, 14], [8, 13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_286

theorem s_K5_p_1470 : FcLB (evalCNF [[3, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1469

theorem s_K5_p_1471 : FcLB (evalCNF [[0, 8], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1470

theorem s_K5_p_1472 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1288

theorem s_K5_p_1473 : FcLB (evalCNF [[12, 14], [1, 9, 11], [9, 12, 13], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1034 s_K5_p_283

theorem s_K5_p_1474 : FcLB (evalCNF [[12, 14], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1473

theorem s_K5_p_1475 : FcLB (evalCNF [[0, 8], [12, 14], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1474

theorem s_K5_p_1476 : FcLB (evalCNF [[1, 9, 11], [8, 11, 13], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_241

theorem s_K5_p_1477 : FcLB (evalCNF [[1, 9, 11], [9, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1476

theorem s_K5_p_1478 : FcLB (evalCNF [[0, 8], [1, 9, 11], [9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1477

theorem s_K5_p_1479 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1075

theorem s_K5_p_1480 : FcLB (evalCNF [[0], [1, 9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1479

theorem s_K5_p_1481 : FcLB (evalCNF [[0, 8], [1, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1364

theorem s_K5_p_1482 : FcLB (evalCNF [[1, 9], [3, 12], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1483 : FcLB (evalCNF [[1, 9], [3, 12, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1482

theorem s_K5_p_1484 : FcLB (evalCNF [[8], [1, 9], [3, 12, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1483

theorem s_K5_p_1485 : FcLB (evalCNF [[1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1469

theorem s_K5_p_1486 : FcLB (evalCNF [[13, 14], [3, 12, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_285

theorem s_K5_p_1487 : FcLB (evalCNF [[1, 9], [13, 14], [3, 12, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1486

theorem s_K5_p_1488 : FcLB (evalCNF [[0], [1, 9], [13, 14], [3, 12, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1487

theorem s_K5_p_1489 : FcLB (evalCNF [[0, 8], [3, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1490 : FcLB (evalCNF [[0, 8], [3, 12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1489

theorem s_K5_p_1491 : FcLB (evalCNF [[9], [0, 8], [3, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1490

theorem s_K5_p_1492 : FcLB (evalCNF [[0, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1469

theorem s_K5_p_1493 : FcLB (evalCNF [[12, 13], [3, 12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_1494 : FcLB (evalCNF [[0, 8], [12, 13], [3, 12, 14], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1493

theorem s_K5_p_1495 : FcLB (evalCNF [[1], [0, 8], [12, 13], [3, 12, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1494

theorem s_K5_p_1496 : FcLB (evalCNF [[1, 9], [12, 14], [8, 13, 14], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_286

theorem s_K5_p_1497 : FcLB (evalCNF [[0, 8], [1, 9], [12, 14], [8, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1496

theorem s_K5_p_1498 : FcLB (evalCNF [[0, 8], [1, 9], [8, 13, 14], [9, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_1499 : FcLB (evalCNF [[3, 14], [9, 13], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
