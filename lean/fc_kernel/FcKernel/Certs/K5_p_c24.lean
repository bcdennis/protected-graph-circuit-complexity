import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c8
import FcKernel.Certs.K5_p_c9
import FcKernel.Certs.K5_p_c11
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c14
import FcKernel.Certs.K5_p_c23

namespace FcKernel.Certs

theorem s_K5_p_6000 : FcLB (evalCNF [[5, 7], [9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_670

theorem s_K5_p_6001 : FcLB (evalCNF [[9, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_333

theorem s_K5_p_6002 : FcLB (evalCNF [[12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5986

theorem s_K5_p_6003 : FcLB (evalCNF [[5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1099

theorem s_K5_p_6004 : FcLB (evalCNF [[13, 14], [5, 9, 10], [9, 12, 13], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1045 s_K5_p_757

theorem s_K5_p_6005 : FcLB (evalCNF [[13, 14], [5, 9, 10], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6004

theorem s_K5_p_6006 : FcLB (evalCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_334

theorem s_K5_p_6007 : FcLB (evalCNF [[9, 13], [7, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1101

theorem s_K5_p_6008 : FcLB (evalCNF [[11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1143

theorem s_K5_p_6009 : FcLB (evalCNF [[9, 12], [11, 14], [9, 10, 11], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1061

theorem s_K5_p_6010 : FcLB (evalCNF [[9, 12], [11, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6009

theorem s_K5_p_6011 : FcLB (evalCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 5 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 5 true = [[9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 7 false = [[9, 12, 13], [10, 12, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[9, 12, 13], [10, 12, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 7 true = [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 9 false = [[12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 9 true = [[11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 10 false = [[5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 10 true = [[9, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 11 false = [[13, 14], [5, 9, 10], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[13, 14], [5, 9, 10], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 11 true = [[9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 12 false = [[9, 13], [7, 10, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [7, 10, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 12 true = [[11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 13 false = [[9, 12], [11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 13 true = [[5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 14 false = [[11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 14 true = [[9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 12, 13], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6001)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6001) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6001)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6010) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6002) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6002)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6010) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6003) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6003)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6010) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6005) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6005)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6010) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6007) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6007)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6010) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6010) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6008)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6012 : FcLB (evalCNF [[0, 5, 7], [9, 12, 13], [11, 13, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6000 s_K5_p_6011

theorem s_K5_p_6013 : FcLB (evalCNF [[0, 5, 7], [11, 13, 14], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6012

theorem s_K5_p_6014 : FcLB (evalCNF [[9, 12, 13], [0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_440

theorem s_K5_p_6015 : FcLB (evalCNF [[7, 8], [10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2435

theorem s_K5_p_6016 : FcLB (evalCNF [[8, 14], [10, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6017 : FcLB (evalCNF [[10, 14], [8, 11, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6016

theorem s_K5_p_6018 : FcLB (evalCNF [[5], [10, 14], [11, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1046

theorem s_K5_p_6019 : FcLB (evalCNF [[5, 10], [10, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6020 : FcLB (evalCNF [[10, 14], [5, 10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6019

theorem s_K5_p_6021 : FcLB (evalCNF [[5, 8], [5, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6022 : FcLB (evalCNF [[14], [5, 8], [5, 11]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6021

theorem s_K5_p_6023 : FcLB (evalCNF [[5, 8], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6024 : FcLB (evalCNF [[5, 8], [8, 11, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6023

theorem s_K5_p_6025 : FcLB (evalCNF [[5, 8], [5, 10], [8, 14], [10, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6026 : FcLB (evalCNF [[5], [10, 14]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_73

theorem s_K5_p_6027 : FcLB (evalCNF [[5, 8], [10, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6026

theorem s_K5_p_6028 : FcLB (evalCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]]) 6 :=
  have hn : isNormCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 5 false = [[8], [10, 11], [10, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 5 true = [[10, 14], [8, 11, 14]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 8 false = [[5], [10, 14], [11, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [10, 14], [11, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 8 true = [[10, 14], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 10 false = [[14], [5, 8], [5, 11]] := rfl
  have hn0_10 : isNormCNF [[14], [5, 8], [5, 11]] = true := rfl
  have hr1_10 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 10 true = [[5, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 11 false = [[5, 8], [5, 10], [8, 14], [10, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 8], [5, 10], [8, 14], [10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 11 true = [[5, 8], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 14 false = [[10], [5, 8], [8, 11]] := rfl
  have hn0_14 : isNormCNF [[10], [5, 8], [8, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] 14 true = [[5, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 8, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6017) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6017) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6017) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6017)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2418) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6017) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6017)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6020) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6020) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6020) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6020)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6024) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6024)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6024) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6024)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6027) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6027)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_6029 : FcLB (evalCNF [[5, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6028 s_K5_p_500

theorem s_K5_p_6030 : FcLB (evalCNF [[5, 8], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6029

theorem s_K5_p_6031 : FcLB (evalCNF [[7, 14], [11, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6032 : FcLB (evalCNF [[11, 14], [7, 10, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6031

theorem s_K5_p_6033 : FcLB (evalCNF [[5, 11], [11, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6034 : FcLB (evalCNF [[11, 14], [5, 10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6033

theorem s_K5_p_6035 : FcLB (evalCNF [[5, 7], [5, 11], [7, 14], [11, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6036 : FcLB (evalCNF [[5], [11, 14]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_69

theorem s_K5_p_6037 : FcLB (evalCNF [[5, 7], [11, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6036

theorem s_K5_p_6038 : FcLB (evalCNF [[5, 7], [5, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6039 : FcLB (evalCNF [[14], [5, 7], [5, 10]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6038

theorem s_K5_p_6040 : FcLB (evalCNF [[5, 7], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6041 : FcLB (evalCNF [[5, 7], [7, 10, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6040

theorem s_K5_p_6042 : FcLB (evalCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]]) 6 :=
  have hn : isNormCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 5 false = [[7], [10, 11], [11, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 5 true = [[11, 14], [7, 10, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 7 false = [[5], [10, 14], [11, 14]] := rfl
  have hn0_7 : isNormCNF [[5], [10, 14], [11, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 7 true = [[11, 14], [5, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[11, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 10 false = [[5, 7], [5, 11], [7, 14], [11, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 7], [5, 11], [7, 14], [11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 10 true = [[5, 7], [11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 11 false = [[14], [5, 7], [5, 10]] := rfl
  have hn0_11 : isNormCNF [[14], [5, 7], [5, 10]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 11 true = [[5, 7], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 14 false = [[11], [5, 7], [7, 10]] := rfl
  have hn0_14 : isNormCNF [[11], [5, 7], [7, 10]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 14]] 14 true = [[5, 7], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 10, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6032) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6032) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6032) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6032)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2421) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6032) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6032)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6034) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6034) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6018) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6034) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6034)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6037) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6037)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6037) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6037)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6039) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6039) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6041) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6041)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_6043 : FcLB (evalCNF [[5, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6042 s_K5_p_661

theorem s_K5_p_6044 : FcLB (evalCNF [[5, 7], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6043

theorem s_K5_p_6045 : FcLB (evalCNF [[7, 14], [8, 11, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1201

theorem s_K5_p_6046 : FcLB (evalCNF [[5, 11], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6047 : FcLB (evalCNF [[5, 11], [8, 11, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6046

theorem s_K5_p_6048 : FcLB (evalCNF [[5], [7, 14]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_24

theorem s_K5_p_6049 : FcLB (evalCNF [[5, 11], [7, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6048

theorem s_K5_p_6050 : FcLB (evalCNF [[5], [7, 14], [8, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1201

theorem s_K5_p_6051 : FcLB (evalCNF [[5, 7], [7, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6052 : FcLB (evalCNF [[7, 14], [5, 7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6051

theorem s_K5_p_6053 : FcLB (evalCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]]) 6 :=
  have hn : isNormCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 5 false = [[11], [7, 8], [7, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 5 true = [[7, 14], [8, 11, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 7 false = [[14], [5, 8], [5, 11]] := rfl
  have hn0_7 : isNormCNF [[14], [5, 8], [5, 11]] = true := rfl
  have hr1_7 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 7 true = [[5, 11], [8, 11, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 8 false = [[5, 7], [5, 11], [7, 14], [11, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [5, 11], [7, 14], [11, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 8 true = [[5, 11], [7, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 11], [7, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 11 false = [[5], [7, 14], [8, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [7, 14], [8, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 11 true = [[7, 14], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[7, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 14 false = [[7], [5, 11], [8, 11]] := rfl
  have hn0_14 : isNormCNF [[7], [5, 11], [8, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 11], [7, 14], [5, 7, 8], [8, 11, 14]] 14 true = [[5, 11], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[5, 11], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6045) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6045) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6045) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2424) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6045) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6045)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6047) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6047) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6022) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6047) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6047)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6049) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6035) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6049) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6049)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6050) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6050) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6052) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6052)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_6054 : FcLB (evalCNF [[5, 11], [5, 7, 8], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6053 s_K5_p_393

theorem s_K5_p_6055 : FcLB (evalCNF [[5, 11], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6054

theorem s_K5_p_6056 : FcLB (evalCNF [[8, 14], [7, 10, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1201

theorem s_K5_p_6057 : FcLB (evalCNF [[5], [8, 14]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_20

theorem s_K5_p_6058 : FcLB (evalCNF [[5, 10], [8, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6057

theorem s_K5_p_6059 : FcLB (evalCNF [[5, 10], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6060 : FcLB (evalCNF [[5, 10], [7, 10, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6059

theorem s_K5_p_6061 : FcLB (evalCNF [[5, 8], [8, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6062 : FcLB (evalCNF [[8, 14], [5, 7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6061

theorem s_K5_p_6063 : FcLB (evalCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]]) 6 :=
  have hn : isNormCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 5 false = [[10], [7, 8], [8, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 5 true = [[8, 14], [7, 10, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 7 false = [[5, 8], [5, 10], [8, 14], [10, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [5, 10], [8, 14], [10, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 7 true = [[5, 10], [8, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 10], [8, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 8 false = [[14], [5, 7], [5, 10]] := rfl
  have hn0_8 : isNormCNF [[14], [5, 7], [5, 10]] = true := rfl
  have hr1_8 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 8 true = [[5, 10], [7, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10], [7, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 10 false = [[5], [7, 14], [8, 14]] := rfl
  have hn0_10 : isNormCNF [[5], [7, 14], [8, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 10 true = [[8, 14], [5, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[8, 14], [5, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 14 false = [[8], [5, 10], [7, 10]] := rfl
  have hn0_14 : isNormCNF [[8], [5, 10], [7, 10]] = true := rfl
  have hr1_14 : restrictCNF [[5, 10], [8, 14], [5, 7, 8], [7, 10, 14]] 14 true = [[5, 10], [5, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[5, 10], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 10, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6056) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6056) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6056) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2427) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6056) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6056)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6058) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6058) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6025) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6058) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6058)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6039) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6039) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6060) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6060)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6039) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6039) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6060) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6060)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6050) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6050) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6062) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6062)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_6064 : FcLB (evalCNF [[5, 10], [5, 7, 8], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6063 s_K5_p_792

theorem s_K5_p_6065 : FcLB (evalCNF [[5, 10], [5, 7, 8], [8, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6064

theorem s_K5_p_6066 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6043

theorem s_K5_p_6067 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_498

theorem s_K5_p_6068 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6067

theorem s_K5_p_6069 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [8, 11, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6029

theorem s_K5_p_6070 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_663

theorem s_K5_p_6071 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6070

theorem s_K5_p_6072 : FcLB (evalCNF [[7, 8], [7, 10], [8, 11], [10, 11]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6073 : FcLB (evalCNF [[10], [5, 8], [8, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6023

theorem s_K5_p_6074 : FcLB (evalCNF [[8, 11], [5, 10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6046

theorem s_K5_p_6075 : FcLB (evalCNF [[11], [5, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6040

theorem s_K5_p_6076 : FcLB (evalCNF [[7, 10], [5, 10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6059

theorem s_K5_p_6077 : FcLB (evalCNF [[7], [5, 11], [8, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6046

theorem s_K5_p_6078 : FcLB (evalCNF [[8, 11], [5, 7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6023

theorem s_K5_p_6079 : FcLB (evalCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]]) 6 :=
  have hn : isNormCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 5 false = [[7, 8], [7, 10], [8, 11], [10, 11]] := rfl
  have hr1_5 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 5 true = [[7, 10], [8, 11]] := rfl
  have hr0_7 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 7 false = [[10], [5, 8], [8, 11]] := rfl
  have hn0_7 : isNormCNF [[10], [5, 8], [8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 7 true = [[8, 11], [5, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[8, 11], [5, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 8 false = [[11], [5, 7], [7, 10]] := rfl
  have hn0_8 : isNormCNF [[11], [5, 7], [7, 10]] = true := rfl
  have hr1_8 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 8 true = [[7, 10], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 10], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 10 false = [[7], [5, 11], [8, 11]] := rfl
  have hn0_10 : isNormCNF [[7], [5, 11], [8, 11]] = true := rfl
  have hr1_10 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 10 true = [[8, 11], [5, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[8, 11], [5, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 11 false = [[8], [5, 10], [7, 10]] := rfl
  have hn0_11 : isNormCNF [[8], [5, 10], [7, 10]] = true := rfl
  have hr1_11 : restrictCNF [[7, 10], [8, 11], [5, 7, 8], [5, 10, 11]] 11 true = [[7, 10], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[7, 10], [5, 7, 8]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2799) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_2799) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2799) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2799)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6072) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2799) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2799)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6073) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6073) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6074) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6073) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6073) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6074) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6073) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6073) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6074) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6074)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6075) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6075) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6076) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6075) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6075) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6076) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6076)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6077) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6077) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6078) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6078)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_6080 : FcLB (evalCNF [[5, 7], [7, 10], [5, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_654

theorem s_K5_p_6081 : FcLB (evalCNF [[7, 10], [5, 7, 8], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6080

theorem s_K5_p_6082 : FcLB (evalCNF [[7, 10], [5, 7, 8], [5, 10, 11], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6079 s_K5_p_6081

theorem s_K5_p_6083 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6082

theorem s_K5_p_6084 : FcLB (evalCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 5 false = [[7, 8], [10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 5 true = [[7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 7 false = [[5, 8], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 7 true = [[5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[5, 7], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[5, 11], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [5, 7, 8], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[5, 10], [5, 7, 8], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [5, 7, 8], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[5, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[5, 7, 8], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[5, 7, 8], [5, 10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 7, 8], [5, 10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[5, 7, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km4 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6065)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6068)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6015) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_K5_p_6066) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6030)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6030)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6068)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_K5_p_6069) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6044)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6044) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6044)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_K5_p_6066) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6055) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6055)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6068)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_K5_p_6069) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6065)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6065) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6065)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6068) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6068)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6068) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6071) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6083)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6085 : FcLB (evalCNF [[5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6084

theorem s_K5_p_6086 : FcLB (evalCNF [[0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6085

theorem s_K5_p_6087 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_507

theorem s_K5_p_6088 : FcLB (evalCNF [[2, 12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6087 s_K5_p_6084

theorem s_K5_p_6089 : FcLB (evalCNF [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6088

theorem s_K5_p_6090 : FcLB (evalCNF [[9, 13], [5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_65

theorem s_K5_p_6091 : FcLB (evalCNF [[7, 8], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2767

theorem s_K5_p_6092 : FcLB (evalCNF [[5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6028

theorem s_K5_p_6093 : FcLB (evalCNF [[5, 8], [10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6092

theorem s_K5_p_6094 : FcLB (evalCNF [[5, 7], [7, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6043

theorem s_K5_p_6095 : FcLB (evalCNF [[7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6053 s_K5_p_424

theorem s_K5_p_6096 : FcLB (evalCNF [[7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6095

theorem s_K5_p_6097 : FcLB (evalCNF [[5, 7, 8], [5, 9, 10], [7, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6064

theorem s_K5_p_6098 : FcLB (evalCNF [[5, 7, 8], [7, 10, 14], [8, 11, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2767

theorem s_K5_p_6099 : FcLB (evalCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_806

theorem s_K5_p_6100 : FcLB (evalCNF [[7, 10], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6082

theorem s_K5_p_6101 : FcLB (evalCNF [[5, 7, 8], [7, 10, 14], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_27

theorem s_K5_p_6102 : FcLB (evalCNF [[5, 7, 8], [7, 10, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6101

theorem s_K5_p_6103 : FcLB (evalCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 5 false = [[7, 8], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 5 true = [[7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 7 false = [[5, 8], [10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 7 true = [[5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 8 false = [[5, 7], [7, 10, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [7, 10, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 8 true = [[7, 10, 14], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 10, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 9 false = [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 9 true = [[5, 7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 10 false = [[7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[7, 14], [5, 7, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 10 true = [[5, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 11 false = [[5, 7, 8], [5, 9, 10], [7, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 7, 8], [5, 9, 10], [7, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 11 true = [[5, 7, 8], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 13 false = [[5, 7, 8], [7, 10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[5, 7, 8], [7, 10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 13 true = [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 14 false = [[7, 10], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 10], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]] 14 true = [[5, 7, 8], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_6066) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6091)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6091) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6091)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6093) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_K5_p_6098) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6094)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6094) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6094)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6102) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6102) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6102) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6066) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6102) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6102)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6099)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6096) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6096)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km2_d1 hn hr0_13 rfl (le_of_ble rfl) s_K5_p_6098) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6097)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6097) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6097)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_K5_p_6098) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6099) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6100)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6104 : FcLB (evalCNF [[2, 9, 13], [5, 7, 8], [7, 10, 14], [5, 9, 10, 11], [8, 11, 13, 14]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6090 s_K5_p_6103

theorem s_K5_p_6105 : FcLB (evalCNF [[2, 9, 13], [7, 10, 14], [0, 5, 7, 8], [5, 9, 10, 11], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6104

theorem s_K5_p_6106 : FcLB (evalCNF [[9, 12], [5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_837

theorem s_K5_p_6107 : FcLB (evalCNF [[7, 8], [8, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2767

theorem s_K5_p_6108 : FcLB (evalCNF [[5, 8], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6029

theorem s_K5_p_6109 : FcLB (evalCNF [[5, 7], [11, 14], [5, 10, 11], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6042

theorem s_K5_p_6110 : FcLB (evalCNF [[5, 7], [11, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6109

theorem s_K5_p_6111 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6054

theorem s_K5_p_6112 : FcLB (evalCNF [[8, 14], [5, 7, 8], [5, 9, 10], [7, 10, 14]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6063 s_K5_p_803

theorem s_K5_p_6113 : FcLB (evalCNF [[8, 14], [5, 7, 8], [5, 9, 10], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6112

theorem s_K5_p_6114 : FcLB (evalCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_433

theorem s_K5_p_6115 : FcLB (evalCNF [[5, 8], [8, 11], [5, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_6116 : FcLB (evalCNF [[8, 11], [5, 7, 8], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6115

theorem s_K5_p_6117 : FcLB (evalCNF [[8, 11], [5, 7, 8], [5, 10, 11], [7, 10, 12]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6079 s_K5_p_6116

theorem s_K5_p_6118 : FcLB (evalCNF [[8, 11], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6117

theorem s_K5_p_6119 : FcLB (evalCNF [[5, 7, 8], [8, 11, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6101

theorem s_K5_p_6120 : FcLB (evalCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 5 false = [[7, 8], [8, 11, 14], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 5 true = [[8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 7 false = [[5, 8], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [8, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 7 true = [[8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 8 false = [[5, 7], [11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 8 true = [[5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 9 false = [[5, 7, 8], [5, 10, 11], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[5, 7, 8], [5, 10, 11], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 9 true = [[5, 7, 8], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[5, 7, 8], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 10 false = [[5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 10 true = [[5, 7, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 11 false = [[8, 14], [5, 7, 8], [5, 9, 10], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[8, 14], [5, 7, 8], [5, 9, 10], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 11 true = [[5, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 12 false = [[5, 7, 8], [7, 10, 14], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[5, 7, 8], [7, 10, 14], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 12 true = [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 14 false = [[8, 11], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[8, 11], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]] 14 true = [[5, 7, 8], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_6069) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6107) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6107)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_K5_p_6098) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6108)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6119) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6119) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6119) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6119)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6069) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6119) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6119)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km2_d1 hn hr0_12 rfl (le_of_ble rfl) s_K5_p_6098) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6111)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6111) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6111)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6113) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6113)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6098) (fg_km1_d1 hn hr0_12 rfl (le_of_ble rfl) s_K5_p_6098) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6114) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6118)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6121 : FcLB (evalCNF [[2, 9, 12], [5, 7, 8], [8, 11, 14], [5, 9, 10, 11], [7, 10, 12, 14]]) 13 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6106 s_K5_p_6120

theorem s_K5_p_6122 : FcLB (evalCNF [[2, 9, 12], [8, 11, 14], [0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6121

theorem s_K5_p_6123 : FcLB (evalCNF [[5, 7, 8], [5, 9, 11], [7, 12, 14], [2, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_439

theorem s_K5_p_6124 : FcLB (evalCNF [[5, 9, 11], [7, 12, 14], [0, 5, 7, 8], [2, 9, 12, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6123

theorem s_K5_p_6125 : FcLB (evalCNF [[5, 7, 8], [5, 9, 10], [8, 13, 14], [2, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_821

theorem s_K5_p_6126 : FcLB (evalCNF [[5, 9, 10], [8, 13, 14], [0, 5, 7, 8], [2, 9, 12, 13], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6125

theorem s_K5_p_6127 : FcLB (evalCNF [[8, 13], [10, 12], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6128 : FcLB (evalCNF [[10, 12], [8, 11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6127

theorem s_K5_p_6129 : FcLB (evalCNF [[10, 12], [5, 9, 10], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_738

theorem s_K5_p_6130 : FcLB (evalCNF [[10, 12], [9, 12, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6129

theorem s_K5_p_6131 : FcLB (evalCNF [[5, 8], [8, 11, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_324

theorem s_K5_p_6132 : FcLB (evalCNF [[9, 12], [10, 12], [5, 9, 10]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_6133 : FcLB (evalCNF [[9, 12], [10, 12], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6132

theorem s_K5_p_6134 : FcLB (evalCNF [[12], [5, 8], [8, 11], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6115

theorem s_K5_p_6135 : FcLB (evalCNF [[5, 8], [8, 11], [5, 9, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_6136 : FcLB (evalCNF [[12], [5, 8], [8, 11], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6135

theorem s_K5_p_6137 : FcLB (evalCNF [[8], [9, 12], [10, 12], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6132

theorem s_K5_p_6138 : FcLB (evalCNF [[5, 8], [8, 11], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6135

theorem s_K5_p_6139 : FcLB (evalCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]]) 8 :=
  have hn : isNormCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 5 false = [[8], [9, 12], [10, 12], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 5 true = [[8, 11], [9, 12], [10, 12]] := rfl
  have hn1_5 : isNormCNF [[8, 11], [9, 12], [10, 12]] = true := rfl
  have hr0_8 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 8 false = [[5], [11], [9, 12], [10, 12]] := rfl
  have hn0_8 : isNormCNF [[5], [11], [9, 12], [10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 8 true = [[9, 12], [10, 12], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 9 false = [[12], [5, 8], [8, 11], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[12], [5, 8], [8, 11], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 9 true = [[5, 8], [8, 11], [10, 12]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [8, 11], [10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 10 false = [[12], [5, 8], [8, 11], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[12], [5, 8], [8, 11], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 10 true = [[5, 8], [8, 11], [9, 12]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [8, 11], [9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 11 false = [[8], [9, 12], [10, 12], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[8], [9, 12], [10, 12], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 11 true = [[5, 8], [9, 12], [10, 12]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [9, 12], [10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 12 false = [[9], [10], [5, 8], [8, 11]] := rfl
  have hn0_12 : isNormCNF [[9], [10], [5, 8], [8, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] 12 true = [[5, 8], [8, 11], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [8, 11], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6133)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1744)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km3 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1744) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6138)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km3 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km3 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6133)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6133)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6138) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6133) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6133)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6134)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6134) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6138)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6136) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6138)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6137) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6138)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6140 : FcLB (evalCNF [[10, 12], [11, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6141 : FcLB (evalCNF [[5], [10, 12], [11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6140

theorem s_K5_p_6142 : FcLB (evalCNF [[5, 8], [9, 13], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6143 : FcLB (evalCNF [[5, 8], [8, 11, 13], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6142

theorem s_K5_p_6144 : FcLB (evalCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 5 false = [[8], [10, 12], [9, 10, 11], [9, 12, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 5 true = [[10, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[10, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 8 false = [[5], [10, 12], [11, 13], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[5], [10, 12], [11, 13], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 8 true = [[10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 9 false = [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 9 true = [[5, 8], [10, 12], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [10, 12], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 10 false = [[12], [5, 8], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [5, 8], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 10 true = [[5, 8], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 11 false = [[5, 8], [8, 13], [10, 12], [5, 9, 10], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 8], [8, 13], [10, 12], [5, 9, 10], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 11 true = [[5, 8], [10, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [10, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 12 false = [[10], [5, 8], [9, 13], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [5, 8], [9, 13], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 12 true = [[5, 8], [8, 11, 13], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 13 false = [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 13 true = [[5, 8], [10, 12], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [10, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km5 hn hn0_8 hr1_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6128 rfl (le_of_ble rfl) s_K5_p_904) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km5 hn hn1_10 hr1_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6128 rfl (le_of_ble rfl) s_K5_p_904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km5 hn hn0_12 hr1_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6128 rfl (le_of_ble rfl) s_K5_p_904) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_904) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6130) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km5 hn hn1_10 hr0_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6141 rfl (le_of_ble rfl) s_K5_p_6130) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6130) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6130) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6130)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6141 rfl (le_of_ble rfl) s_K5_p_6130) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6131) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6130) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6130) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6130)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_502)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_778)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km5 hn hn0_12 hr1_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6143 rfl (le_of_ble rfl) s_K5_p_327) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_327) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_778) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_778)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6131) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6131)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6145 : FcLB (evalCNF [[7, 12], [11, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6146 : FcLB (evalCNF [[11, 13], [7, 10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6145

theorem s_K5_p_6147 : FcLB (evalCNF [[11, 13], [5, 9, 11], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_240

theorem s_K5_p_6148 : FcLB (evalCNF [[11, 13], [9, 12, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6147

theorem s_K5_p_6149 : FcLB (evalCNF [[9, 13], [11, 13], [5, 9, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8

theorem s_K5_p_6150 : FcLB (evalCNF [[9, 13], [11, 13], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6149

theorem s_K5_p_6151 : FcLB (evalCNF [[13], [5, 7], [7, 10], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6080

theorem s_K5_p_6152 : FcLB (evalCNF [[7], [9, 13], [11, 13], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6149

theorem s_K5_p_6153 : FcLB (evalCNF [[5, 7], [7, 10], [5, 9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_654

theorem s_K5_p_6154 : FcLB (evalCNF [[13], [5, 7], [7, 10], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6153

theorem s_K5_p_6155 : FcLB (evalCNF [[5, 7], [7, 10], [5, 9, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6153

theorem s_K5_p_6156 : FcLB (evalCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]]) 8 :=
  have hn : isNormCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 5 false = [[7], [9, 13], [11, 13], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 5 true = [[7, 10], [9, 13], [11, 13]] := rfl
  have hn1_5 : isNormCNF [[7, 10], [9, 13], [11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 7 false = [[5], [10], [9, 13], [11, 13]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [9, 13], [11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 7 true = [[9, 13], [11, 13], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[9, 13], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 9 false = [[13], [5, 7], [7, 10], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[13], [5, 7], [7, 10], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 9 true = [[5, 7], [7, 10], [11, 13]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [7, 10], [11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 10 false = [[7], [9, 13], [11, 13], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[7], [9, 13], [11, 13], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 10 true = [[5, 7], [9, 13], [11, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [9, 13], [11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 11 false = [[13], [5, 7], [7, 10], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[13], [5, 7], [7, 10], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 11 true = [[5, 7], [7, 10], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [7, 10], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 13 false = [[9], [11], [5, 7], [7, 10]] := rfl
  have hn0_13 : isNormCNF [[9], [11], [5, 7], [7, 10]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] 13 true = [[5, 7], [7, 10], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [7, 10], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km3 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_2173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_2173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_2173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km3 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_2173) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6155)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km3 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km3 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km3 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6150)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6155) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6150) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6150)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6155)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6152) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6155)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km3 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6154) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6155)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6157 : FcLB (evalCNF [[5, 7], [7, 10, 12], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_783

theorem s_K5_p_6158 : FcLB (evalCNF [[5, 7], [9, 12], [7, 10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6159 : FcLB (evalCNF [[5, 7], [7, 10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6158

theorem s_K5_p_6160 : FcLB (evalCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 5 false = [[7], [11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 5 true = [[11, 13], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[11, 13], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 7 false = [[5], [10, 12], [11, 13], [9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[5], [10, 12], [11, 13], [9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 7 true = [[11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 9 false = [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_9 : isNormCNF [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 9 true = [[5, 7], [11, 13], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [11, 13], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 10 false = [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[5, 7], [7, 12], [11, 13], [5, 9, 11], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 10 true = [[5, 7], [11, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [11, 13], [9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 11 false = [[13], [5, 7], [5, 9, 10], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[13], [5, 7], [5, 9, 10], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 11 true = [[5, 7], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 12 false = [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 12 true = [[5, 7], [11, 13], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 13 false = [[11], [5, 7], [9, 12], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[11], [5, 7], [9, 12], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] 13 true = [[5, 7], [7, 10, 12], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [7, 10, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km5 hn hn0_7 hr1_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6146 rfl (le_of_ble rfl) s_K5_p_907) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km5 hn hn1_11 hr1_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6146 rfl (le_of_ble rfl) s_K5_p_907)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_907) (fg_km5 hn hn0_13 hr1_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6146 rfl (le_of_ble rfl) s_K5_p_907) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6157)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km4 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6148) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km4 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6148) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km5 hn hn1_11 hr0_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6141 rfl (le_of_ble rfl) s_K5_p_6148) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6148) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6148)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km4 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6148) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6148)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6141 rfl (le_of_ble rfl) s_K5_p_6148) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6157) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6148) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6148)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km3 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6157)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_386)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_386) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6157)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_785) (fg_km5 hn hn0_13 hr1_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6159 rfl (le_of_ble rfl) s_K5_p_785) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6157)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km3 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6157)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6161 : FcLB (evalCNF [[13], [7, 10], [5, 7, 8], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6081

theorem s_K5_p_6162 : FcLB (evalCNF [[12], [8, 11], [5, 7, 8], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6116

theorem s_K5_p_6163 : FcLB (evalCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]]) 10 :=
  have hn : isNormCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 5 false = [[7, 8], [10, 11], [12, 13], [7, 10, 12], [8, 11, 13]] := rfl
  have hr1_5 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 5 true = [[12, 13], [7, 10, 12], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[12, 13], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 7 false = [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 7 true = [[12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_7 : isNormCNF [[12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 8 false = [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 8 true = [[12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 10 false = [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [7, 12], [12, 13], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 10 true = [[12, 13], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[12, 13], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 11 false = [[5, 10], [8, 13], [12, 13], [5, 7, 8], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [8, 13], [12, 13], [5, 7, 8], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 11 true = [[12, 13], [5, 7, 8], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [5, 7, 8], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 12 false = [[13], [7, 10], [5, 7, 8], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [7, 10], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 12 true = [[5, 7, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 13 false = [[12], [8, 11], [5, 7, 8], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [8, 11], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] 13 true = [[5, 7, 8], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[5, 7, 8], [5, 10, 11], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_924) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6070)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6070)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6070)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_395)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_395) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6070)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_796) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6070)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6067) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6067)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6164 : FcLB (evalCNF [[9, 13], [8, 11, 13], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_422

theorem s_K5_p_6165 : FcLB (evalCNF [[7, 10], [5, 7, 8], [5, 9, 10]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6153

theorem s_K5_p_6166 : FcLB (evalCNF [[7, 10], [5, 7, 8], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6165

theorem s_K5_p_6167 : FcLB (evalCNF [[10], [5, 8], [9, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6142

theorem s_K5_p_6168 : FcLB (evalCNF [[7, 10], [8, 11], [5, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6169 : FcLB (evalCNF [[7, 10], [5, 7, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6168

theorem s_K5_p_6170 : FcLB (evalCNF [[9, 13], [5, 7, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6142

theorem s_K5_p_6171 : FcLB (evalCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 5 false = [[7, 8], [7, 10], [9, 13], [8, 11, 13], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 5 true = [[7, 10], [9, 13], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[7, 10], [9, 13], [8, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 7 false = [[10], [5, 8], [9, 13], [8, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[10], [5, 8], [9, 13], [8, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 7 true = [[9, 13], [8, 11, 13], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[9, 13], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 8 false = [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [7, 10], [9, 13], [11, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 8 true = [[7, 10], [9, 13], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 10], [9, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 9 false = [[13], [7, 10], [5, 7, 8], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[13], [7, 10], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 9 true = [[7, 10], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[7, 10], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 10 false = [[7], [9, 13], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[7], [9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 10 true = [[9, 13], [5, 7, 8], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[9, 13], [5, 7, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 11 false = [[7, 10], [8, 13], [9, 13], [5, 7, 8], [5, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[7, 10], [8, 13], [9, 13], [5, 7, 8], [5, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 11 true = [[7, 10], [9, 13], [5, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[7, 10], [9, 13], [5, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 13 false = [[9], [7, 10], [8, 11], [5, 7, 8]] := rfl
  have hn0_13 : isNormCNF [[9], [7, 10], [8, 11], [5, 7, 8]] = true := rfl
  have hr1_13 : restrictCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] 13 true = [[7, 10], [5, 7, 8], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[7, 10], [5, 7, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km3 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_60)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km3 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_60) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6166)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6164)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km5 hn hn1_9 hr0_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6167 rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6164)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km5 hn hn1_10 hr0_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6167 rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6164)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km4 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6164)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6167 rfl (le_of_ble rfl) s_K5_p_6164) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6166) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6164) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6164)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km3 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6156) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6166)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km5 hn hn1_10 hr1_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6169 rfl (le_of_ble rfl) s_K5_p_6161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6161) (fg_km5 hn hn0_13 hr1_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6169 rfl (le_of_ble rfl) s_K5_p_6161) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6166)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_807)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_427) (fg_km5 hn hn0_13 hr1_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6170 rfl (le_of_ble rfl) s_K5_p_427) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6166)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km3 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_807) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6166)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6172 : FcLB (evalCNF [[9, 12], [7, 10, 12], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_809

theorem s_K5_p_6173 : FcLB (evalCNF [[8, 11], [5, 7, 8], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6135

theorem s_K5_p_6174 : FcLB (evalCNF [[8, 11], [5, 7, 8], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6173

theorem s_K5_p_6175 : FcLB (evalCNF [[11], [5, 7], [9, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6158

theorem s_K5_p_6176 : FcLB (evalCNF [[8, 11], [5, 7, 8], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6168

theorem s_K5_p_6177 : FcLB (evalCNF [[9, 12], [5, 7, 8], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6158

theorem s_K5_p_6178 : FcLB (evalCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]]) 10 :=
  have hn : isNormCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 5 false = [[7, 8], [8, 11], [9, 12], [7, 10, 12], [9, 10, 11]] := rfl
  have hr1_5 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 5 true = [[8, 11], [9, 12], [7, 10, 12]] := rfl
  have hn1_5 : isNormCNF [[8, 11], [9, 12], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 7 false = [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [8, 11], [9, 12], [10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 7 true = [[8, 11], [9, 12], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[8, 11], [9, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 8 false = [[11], [5, 7], [9, 12], [7, 10, 12]] := rfl
  have hn0_8 : isNormCNF [[11], [5, 7], [9, 12], [7, 10, 12]] = true := rfl
  have hr1_8 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 8 true = [[9, 12], [7, 10, 12], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[9, 12], [7, 10, 12], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 9 false = [[12], [8, 11], [5, 7, 8], [5, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[12], [8, 11], [5, 7, 8], [5, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 9 true = [[8, 11], [5, 7, 8], [7, 10, 12]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [5, 7, 8], [7, 10, 12]] = true := rfl
  have hr0_10 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 10 false = [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[7, 12], [8, 11], [9, 12], [5, 7, 8], [5, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 10 true = [[8, 11], [9, 12], [5, 7, 8]] := rfl
  have hn1_10 : isNormCNF [[8, 11], [9, 12], [5, 7, 8]] = true := rfl
  have hr0_11 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 11 false = [[8], [9, 12], [5, 9, 10], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[8], [9, 12], [5, 9, 10], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 11 true = [[9, 12], [5, 7, 8], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[9, 12], [5, 7, 8], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 12 false = [[9], [7, 10], [8, 11], [5, 7, 8]] := rfl
  have hn0_12 : isNormCNF [[9], [7, 10], [8, 11], [5, 7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] 12 true = [[8, 11], [5, 7, 8], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[8, 11], [5, 7, 8], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km3 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km3 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_832) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6174)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6139) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6174)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km5 hn hn1_9 hr0_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6175 rfl (le_of_ble rfl) s_K5_p_6172) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6172) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6172) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km5 hn hn1_11 hr0_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6175 rfl (le_of_ble rfl) s_K5_p_6172) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6172) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6172)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6175 rfl (le_of_ble rfl) s_K5_p_6172) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6174) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6172) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6172)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km5 hn hn1_11 hr1_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6176 rfl (le_of_ble rfl) s_K5_p_6162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6162) (fg_km5 hn hn0_12 hr1_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6176 rfl (le_of_ble rfl) s_K5_p_6162) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6174)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_434)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_434) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6174)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_812) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6177 rfl (le_of_ble rfl) s_K5_p_812) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6174)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6179 : FcLB (evalCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 12 :=
  have hn : isNormCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 5 false = [[7, 8], [7, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 5 true = [[7, 10, 12], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[7, 10, 12], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 7 false = [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[5, 8], [10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 7 true = [[8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 8 false = [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[5, 7], [11, 13], [7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 8 true = [[7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[7, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 9 false = [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[12, 13], [5, 7, 8], [5, 10, 11], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 9 true = [[5, 7, 8], [7, 10, 12], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 10 false = [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[7, 12], [5, 7, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 10 true = [[5, 7, 8], [8, 11, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 7, 8], [8, 11, 13], [9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 11 false = [[8, 13], [5, 7, 8], [5, 9, 10], [7, 10, 12], [9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[8, 13], [5, 7, 8], [5, 9, 10], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 11 true = [[5, 7, 8], [7, 10, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 7, 8], [7, 10, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 12 false = [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[7, 10], [9, 13], [5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 12 true = [[5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 7, 8], [8, 11, 13], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 13 false = [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[8, 11], [9, 12], [5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [9, 12, 13], [5, 9, 10, 11]] 13 true = [[5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 7, 8], [7, 10, 12], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_925) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_925)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6144) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6144)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6160) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6160)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6163)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6163) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6163)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_438)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_438) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_438)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_820)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_820) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_820)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6178) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6171)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6180 : FcLB (evalCNF [[5, 7, 8], [7, 10, 12], [8, 11, 13], [2, 9, 12, 13], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6179

theorem s_K5_p_6181 : FcLB (evalCNF [[7, 10, 12], [8, 11, 13], [0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6180

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6182 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 0 false = [[5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 0 true = [[2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 2 false = [[9, 12, 13], [0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 12, 13], [0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 2 true = [[0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 5 false = [[0, 7, 8], [9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 7, 8], [9, 10, 11], [2, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 5 true = [[2, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 7 false = [[0, 5, 8], [10, 12, 14], [2, 9, 12, 13], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[0, 5, 8], [10, 12, 14], [2, 9, 12, 13], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 7 true = [[2, 9, 12, 13], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[2, 9, 12, 13], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[0, 5, 7], [11, 13, 14], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5, 7], [11, 13, 14], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 9 false = [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 12, 13], [5, 10, 11], [0, 5, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 9 true = [[0, 5, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[5, 9, 11], [7, 12, 14], [0, 5, 7, 8], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 9, 11], [7, 12, 14], [0, 5, 7, 8], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[0, 5, 7, 8], [2, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 7, 8], [2, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[5, 9, 10], [8, 13, 14], [0, 5, 7, 8], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 9, 10], [8, 13, 14], [0, 5, 7, 8], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[0, 5, 7, 8], [2, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 7, 8], [2, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[2, 9, 13], [7, 10, 14], [0, 5, 7, 8], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 9, 13], [7, 10, 14], [0, 5, 7, 8], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[0, 5, 7, 8], [5, 9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 7, 8], [5, 9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[2, 9, 12], [8, 11, 14], [0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 9, 12], [8, 11, 14], [0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 7, 8], [5, 9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[7, 10, 12], [8, 11, 13], [0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[7, 10, 12], [8, 11, 13], [0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_5982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km4 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5980) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5982) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5982)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_6086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6014) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6086) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6086)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5983) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5983)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5999) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5999)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6013) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6013)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6089)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6124) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6124)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6126) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6126)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6105)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6105) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6105)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6122) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6181) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6122)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6183 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6182

theorem s_K5_p_6184 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6183

theorem s_K5_p_6185 : FcLB (evalCNF [[5, 7, 8], [9, 12, 13], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5977

theorem s_K5_p_6186 : FcLB (evalCNF [[9, 12, 13], [0, 5, 7, 8], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6185

theorem s_K5_p_6187 : FcLB (evalCNF [[2, 9, 12, 13], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1094

theorem s_K5_p_6188 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [7, 10, 12, 14], [1, 5, 9, 10, 11], [4, 8, 11, 13, 14]]) 18 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6183

theorem s_K5_p_6189 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [5, 9, 10, 11], [8, 11, 13, 14], [3, 7, 10, 12, 14]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6182

theorem s_K5_p_6190 : FcLB (evalCNF [[0, 5, 7, 8], [2, 9, 12, 13], [8, 11, 13, 14], [1, 5, 9, 10, 11], [3, 7, 10, 12, 14]]) 18 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6189

theorem s_K5_p_6191 : FcLB (evalCNF [[5, 8], [9, 12, 13], [10, 12, 14], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5984

theorem s_K5_p_6192 : FcLB (evalCNF [[5, 8], [9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6191

theorem s_K5_p_6193 : FcLB (evalCNF [[5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6192

theorem s_K5_p_6194 : FcLB (evalCNF [[5, 8], [2, 9, 12, 13], [3, 10, 12, 14], [1, 5, 9, 10, 11], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6193

theorem s_K5_p_6195 : FcLB (evalCNF [[2, 9, 12, 13], [3, 10, 12, 14], [1, 5, 9, 10, 11], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1093

theorem s_K5_p_6196 : FcLB (evalCNF [[4, 13, 14], [5, 9, 10], [9, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6004

theorem s_K5_p_6197 : FcLB (evalCNF [[9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1086

theorem s_K5_p_6198 : FcLB (evalCNF [[10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1079

theorem s_K5_p_6199 : FcLB (evalCNF [[4, 13, 14], [9, 12, 13], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_757

theorem s_K5_p_6200 : FcLB (evalCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6199

theorem s_K5_p_6201 : FcLB (evalCNF [[12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5986

theorem s_K5_p_6202 : FcLB (evalCNF [[12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5988

theorem s_K5_p_6203 : FcLB (evalCNF [[9, 13], [10, 14], [11, 13, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1054

theorem s_K5_p_6204 : FcLB (evalCNF [[9, 13], [10, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6203

theorem s_K5_p_6205 : FcLB (evalCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 11 :=
  have hn : isNormCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 4 false = [[9, 12, 13], [10, 12, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hr1_4 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 4 true = [[9, 12, 13], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[9, 12, 13], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 5 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 5 true = [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 9 false = [[12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[12, 13], [5, 10, 11], [10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 9 true = [[10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 10 false = [[12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[12, 14], [5, 9, 11], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 10 true = [[9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 11 false = [[4, 13, 14], [5, 9, 10], [9, 12, 13], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[4, 13, 14], [5, 9, 10], [9, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 11 true = [[9, 12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 12 false = [[9, 13], [10, 14], [4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [10, 14], [4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 12 true = [[4, 11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[4, 11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 13 false = [[9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [4, 11, 14], [10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 13 true = [[10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 14 false = [[10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[10, 12], [4, 11, 13], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[9, 12, 13], [10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]] 14 true = [[9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 12, 13], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [4, 5, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_5992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_5992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5992) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6200) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6200) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6200) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6200) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6200) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6200) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6200)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6197) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6201)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6201) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6201)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6197) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6202) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6202)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6197) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6196) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6196)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6197) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6204) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6197) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6197) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6198) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6197)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6206 : FcLB (evalCNF [[9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6205

theorem s_K5_p_6207 : FcLB (evalCNF [[0, 5], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6206

theorem s_K5_p_6208 : FcLB (evalCNF [[2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6206

theorem s_K5_p_6209 : FcLB (evalCNF [[10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6205

theorem s_K5_p_6210 : FcLB (evalCNF [[0, 5], [10, 12, 14], [2, 9, 12, 13], [4, 11, 13, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6209

theorem s_K5_p_6211 : FcLB (evalCNF [[3, 12, 14], [5, 9, 11], [9, 12, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5988

theorem s_K5_p_6212 : FcLB (evalCNF [[9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1077

theorem s_K5_p_6213 : FcLB (evalCNF [[11, 13], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1323

theorem s_K5_p_6214 : FcLB (evalCNF [[3, 12, 14], [9, 12, 13], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_283

theorem s_K5_p_6215 : FcLB (evalCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6214

theorem s_K5_p_6216 : FcLB (evalCNF [[12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_5986

theorem s_K5_p_6217 : FcLB (evalCNF [[13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6004

theorem s_K5_p_6218 : FcLB (evalCNF [[9, 12], [11, 14], [10, 12, 14], [5, 9, 10, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1061

theorem s_K5_p_6219 : FcLB (evalCNF [[9, 12], [11, 14], [3, 10, 12, 14], [5, 9, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6218

theorem s_K5_p_6220 : FcLB (evalCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]]) 11 :=
  have hn : isNormCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 3 false = [[9, 12, 13], [10, 12, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hr1_3 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 3 true = [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[9, 12, 13], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 5 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 5 true = [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 9 false = [[12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[12, 13], [5, 10, 11], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 9 true = [[11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 10 false = [[3, 12, 14], [5, 9, 11], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[3, 12, 14], [5, 9, 11], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 10 true = [[9, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 11 false = [[13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[13, 14], [5, 9, 10], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 11 true = [[9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 12 false = [[9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [3, 10, 14], [11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 12 true = [[11, 13, 14], [5, 9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[11, 13, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 13 false = [[9, 12], [11, 14], [3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [11, 14], [3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 13 true = [[3, 10, 12, 14], [5, 9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 10, 12, 14], [5, 9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 14 false = [[11, 13], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [3, 10, 12], [9, 12, 13], [5, 9, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[9, 12, 13], [11, 13, 14], [3, 10, 12, 14], [5, 9, 10, 11]] 14 true = [[9, 12, 13], [5, 9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 12, 13], [5, 9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [3, 5, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6006)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_5991) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6006) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6215) (fg_km4 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6215) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6215) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6215) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6215) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6215) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6215)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6219) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6216)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6219) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6211)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6211) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6211)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6219) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6217) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6217)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6219) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6212)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6219) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6219) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6213)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6221 : FcLB (evalCNF [[11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6220

theorem s_K5_p_6222 : FcLB (evalCNF [[0, 5], [11, 13, 14], [2, 9, 12, 13], [3, 10, 12, 14], [5, 9, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6221

theorem s_K5_p_6223 : FcLB (evalCNF [[0], [9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1091

theorem s_K5_p_6224 : FcLB (evalCNF [[12, 13], [12, 14], [4, 13, 14]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_6225 : FcLB (evalCNF [[12, 13], [3, 12, 14], [4, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6224

theorem s_K5_p_6226 : FcLB (evalCNF [[2, 12, 13], [3, 12, 14], [4, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6225

theorem s_K5_p_6227 : FcLB (evalCNF [[2, 12, 13], [3, 12, 14], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6226

theorem s_K5_p_6228 : FcLB (evalCNF [[2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6227

theorem s_K5_p_6229 : FcLB (evalCNF [[5], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6228

theorem s_K5_p_6230 : FcLB (evalCNF [[12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6201

theorem s_K5_p_6231 : FcLB (evalCNF [[2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6230

theorem s_K5_p_6232 : FcLB (evalCNF [[0], [10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3459

theorem s_K5_p_6233 : FcLB (evalCNF [[0, 5], [12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6230

theorem s_K5_p_6234 : FcLB (evalCNF [[10, 14], [11, 14], [5, 10, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_6235 : FcLB (evalCNF [[10, 14], [4, 11, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6234

theorem s_K5_p_6236 : FcLB (evalCNF [[3, 10, 14], [4, 11, 14], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6235

theorem s_K5_p_6237 : FcLB (evalCNF [[0, 5], [3, 10, 14], [4, 11, 14], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6236

theorem s_K5_p_6238 : FcLB (evalCNF [[0, 5], [3, 10, 14], [5, 10, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6237

theorem s_K5_p_6239 : FcLB (evalCNF [[0, 5], [5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6238

theorem s_K5_p_6240 : FcLB (evalCNF [[2, 13], [3, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6241 : FcLB (evalCNF [[2, 13], [3, 10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6240

theorem s_K5_p_6242 : FcLB (evalCNF [[5], [2, 13], [3, 10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6241

theorem s_K5_p_6243 : FcLB (evalCNF [[10, 14], [5, 10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_6244 : FcLB (evalCNF [[3, 10, 14], [5, 10, 11], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6243

theorem s_K5_p_6245 : FcLB (evalCNF [[2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6244

theorem s_K5_p_6246 : FcLB (evalCNF [[2, 13], [10, 11], [3, 10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3606

theorem s_K5_p_6247 : FcLB (evalCNF [[0], [2, 13], [10, 11], [3, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6246

theorem s_K5_p_6248 : FcLB (evalCNF [[0, 5], [3, 10], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6249 : FcLB (evalCNF [[0, 5], [3, 10, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6248

end FcKernel.Certs
