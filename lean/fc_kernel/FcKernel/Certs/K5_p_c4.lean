import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3

namespace FcKernel.Certs

theorem s_K5_p_1000 : FcLB (evalCNF [[6, 7, 8], [9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_235

theorem s_K5_p_1001 : FcLB (evalCNF [[6, 7, 8], [9, 10, 11], [6, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1000

theorem s_K5_p_1002 : FcLB (evalCNF [[6, 7, 8], [9, 10, 11], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1001

theorem s_K5_p_1003 : FcLB (evalCNF [[6, 7, 8], [1, 9, 10, 11], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1002

theorem s_K5_p_1004 : FcLB (evalCNF [[9, 10, 11], [0, 6, 7, 8], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 17 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1002

theorem s_K5_p_1005 : FcLB (evalCNF [[12, 13], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1006 : FcLB (evalCNF [[11], [12, 13], [12, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1005

theorem s_K5_p_1007 : FcLB (evalCNF [[11, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1008 : FcLB (evalCNF [[12, 13], [11, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1007

theorem s_K5_p_1009 : FcLB (evalCNF [[12, 13], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1010 : FcLB (evalCNF [[10], [12, 13], [13, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1009

theorem s_K5_p_1011 : FcLB (evalCNF [[10, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1012 : FcLB (evalCNF [[12, 13], [10, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1011

theorem s_K5_p_1013 : FcLB (evalCNF [[10, 11], [10, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1014 : FcLB (evalCNF [[13], [10, 11], [10, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1013

theorem s_K5_p_1015 : FcLB (evalCNF [[10, 11], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1016 : FcLB (evalCNF [[10, 11], [11, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1015

theorem s_K5_p_1017 : FcLB (evalCNF [[10, 11], [11, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1018 : FcLB (evalCNF [[12], [10, 11], [11, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1017

theorem s_K5_p_1019 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1020 : FcLB (evalCNF [[10, 11], [10, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1019

theorem s_K5_p_1021 : FcLB (evalCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]]) 6 :=
  have hn : isNormCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 10 false = [[11], [12, 13], [12, 14]] := rfl
  have hr1_10 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 10 true = [[12, 13], [11, 13, 14]] := rfl
  have hr0_11 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 11 false = [[10], [12, 13], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[10], [12, 13], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 11 true = [[12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 12 false = [[13], [10, 11], [10, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [10, 11], [10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 12 true = [[10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 13 false = [[12], [10, 11], [11, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [10, 11], [11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 13 true = [[10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 14 false = [[10, 11], [10, 12], [11, 13], [12, 13]] := rfl
  have hn0_14 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] 14 true = [[10, 11], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [12, 13]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1008) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1008) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1008) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1008)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1008) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1008)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1012) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1012) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1012) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1012)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1016) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1016) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1016)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1020) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1020)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1022 : FcLB (evalCNF [[11, 14], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1023 : FcLB (evalCNF [[12, 14], [11, 13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1022

theorem s_K5_p_1024 : FcLB (evalCNF [[12, 14], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1025 : FcLB (evalCNF [[9], [12, 14], [13, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1024

theorem s_K5_p_1026 : FcLB (evalCNF [[9, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1027 : FcLB (evalCNF [[12, 14], [9, 12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1026

theorem s_K5_p_1028 : FcLB (evalCNF [[9, 11], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1029 : FcLB (evalCNF [[14], [9, 11], [9, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1028

theorem s_K5_p_1030 : FcLB (evalCNF [[9, 11], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1031 : FcLB (evalCNF [[9, 11], [11, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1030

theorem s_K5_p_1032 : FcLB (evalCNF [[9, 11], [9, 12], [11, 14], [12, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1033 : FcLB (evalCNF [[9, 11], [12, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_307

theorem s_K5_p_1034 : FcLB (evalCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]]) 6 :=
  have hn : isNormCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 9 false = [[11], [12, 13], [12, 14]] := rfl
  have hr1_9 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 9 true = [[12, 14], [11, 13, 14]] := rfl
  have hr0_11 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 11 false = [[9], [12, 14], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[9], [12, 14], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 11 true = [[12, 14], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 12 false = [[14], [9, 11], [9, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [9, 11], [9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 12 true = [[9, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 13 false = [[9, 11], [9, 12], [11, 14], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 11], [9, 12], [11, 14], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 13 true = [[9, 11], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 11], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 14 false = [[12], [9, 11], [11, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [9, 11], [11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] 14 true = [[9, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [9, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1023) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1023) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1023) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1023)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1006) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1023) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1023)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1027) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1027) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1027) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1027)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1031) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1031) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1031)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1033) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1033)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1035 : FcLB (evalCNF [[10, 14], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1036 : FcLB (evalCNF [[13, 14], [10, 12, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1035

theorem s_K5_p_1037 : FcLB (evalCNF [[9, 13], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1038 : FcLB (evalCNF [[13, 14], [9, 12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1037

theorem s_K5_p_1039 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [13, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1040 : FcLB (evalCNF [[9, 10], [13, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_352

theorem s_K5_p_1041 : FcLB (evalCNF [[9, 10], [9, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1042 : FcLB (evalCNF [[14], [9, 10], [9, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1041

theorem s_K5_p_1043 : FcLB (evalCNF [[9, 10], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1044 : FcLB (evalCNF [[9, 10], [10, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1043

theorem s_K5_p_1045 : FcLB (evalCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]]) 6 :=
  have hn : isNormCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 9 false = [[10], [12, 13], [13, 14]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 9 true = [[13, 14], [10, 12, 14]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 10 false = [[9], [12, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[9], [12, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 10 true = [[13, 14], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 12 false = [[9, 10], [9, 13], [10, 14], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[9, 10], [9, 13], [10, 14], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 12 true = [[9, 10], [13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 13 false = [[14], [9, 10], [9, 12]] := rfl
  have hn0_13 : isNormCNF [[14], [9, 10], [9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 13 true = [[9, 10], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 14 false = [[13], [9, 10], [10, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [9, 10], [10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] 14 true = [[9, 10], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [9, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1036) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1036) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1036) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1010) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1036) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1036)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1038) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1038) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1025) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1038) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1038)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1040) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1040) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1040)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1042) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1042) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1044) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1044)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1046 : FcLB (evalCNF [[10, 14], [11, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1047 : FcLB (evalCNF [[10, 14], [11, 13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1046

theorem s_K5_p_1048 : FcLB (evalCNF [[9, 13], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1049 : FcLB (evalCNF [[9, 13], [11, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1048

theorem s_K5_p_1050 : FcLB (evalCNF [[9, 13], [10, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_100

theorem s_K5_p_1051 : FcLB (evalCNF [[9], [10, 14], [11, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1046

theorem s_K5_p_1052 : FcLB (evalCNF [[9, 10], [10, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1053 : FcLB (evalCNF [[10, 14], [9, 10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1052

theorem s_K5_p_1054 : FcLB (evalCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]]) 6 :=
  have hn : isNormCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 9 false = [[13], [10, 11], [10, 14]] := rfl
  have hr1_9 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 9 true = [[10, 14], [11, 13, 14]] := rfl
  have hr0_10 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 10 false = [[14], [9, 11], [9, 13]] := rfl
  have hn0_10 : isNormCNF [[14], [9, 11], [9, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 10 true = [[9, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 11 false = [[9, 10], [9, 13], [10, 14], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [9, 13], [10, 14], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 11 true = [[9, 13], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 13], [10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 13 false = [[9], [10, 14], [11, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [10, 14], [11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 13 true = [[10, 14], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[10, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 14 false = [[10], [9, 13], [11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [9, 13], [11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] 14 true = [[9, 13], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 13], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1047) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1047) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1047) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1014) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1047) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1047)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1049) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1049) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1049)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1029) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1049) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1049)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1050) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1039) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1050) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1050)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1051) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1051) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1053) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1053)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1055 : FcLB (evalCNF [[11, 14], [10, 12, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1046

theorem s_K5_p_1056 : FcLB (evalCNF [[9, 12], [11, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_145

theorem s_K5_p_1057 : FcLB (evalCNF [[9, 12], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1058 : FcLB (evalCNF [[9, 12], [10, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1057

theorem s_K5_p_1059 : FcLB (evalCNF [[9, 11], [11, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1060 : FcLB (evalCNF [[11, 14], [9, 10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1059

theorem s_K5_p_1061 : FcLB (evalCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]]) 6 :=
  have hn : isNormCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 9 false = [[12], [10, 11], [11, 14]] := rfl
  have hr1_9 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 9 true = [[11, 14], [10, 12, 14]] := rfl
  have hr0_10 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 10 false = [[9, 11], [9, 12], [11, 14], [12, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [9, 12], [11, 14], [12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 10 true = [[9, 12], [11, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 11 false = [[14], [9, 10], [9, 12]] := rfl
  have hn0_11 : isNormCNF [[14], [9, 10], [9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 11 true = [[9, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 12 false = [[9], [10, 14], [11, 14]] := rfl
  have hn0_12 : isNormCNF [[9], [10, 14], [11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 12 true = [[11, 14], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[11, 14], [9, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 14 false = [[11], [9, 12], [10, 12]] := rfl
  have hn0_14 : isNormCNF [[11], [9, 12], [10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] 14 true = [[9, 12], [9, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[9, 12], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1055) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1055) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1055) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1055)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1018) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1055) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1055)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1056) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1056) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1032) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1056) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1056)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1042) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1042) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1058) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1042) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1042) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1058) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1058)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1051) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1051) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1060) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1060)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1062 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1063 : FcLB (evalCNF [[10, 12], [11, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_135

theorem s_K5_p_1064 : FcLB (evalCNF [[12], [9, 11], [11, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1030

theorem s_K5_p_1065 : FcLB (evalCNF [[11, 13], [9, 12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1048

theorem s_K5_p_1066 : FcLB (evalCNF [[13], [9, 10], [10, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1043

theorem s_K5_p_1067 : FcLB (evalCNF [[10, 12], [9, 12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1057

theorem s_K5_p_1068 : FcLB (evalCNF [[10], [9, 13], [11, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1048

theorem s_K5_p_1069 : FcLB (evalCNF [[11, 13], [9, 10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1030

theorem s_K5_p_1070 : FcLB (evalCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]]) 6 :=
  have hn : isNormCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 9 false = [[10, 11], [10, 12], [11, 13], [12, 13]] := rfl
  have hr1_9 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 9 true = [[10, 12], [11, 13]] := rfl
  have hr0_10 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 10 false = [[12], [9, 11], [11, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [9, 11], [11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 10 true = [[11, 13], [9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 11 false = [[13], [9, 10], [10, 12]] := rfl
  have hn0_11 : isNormCNF [[13], [9, 10], [10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 11 true = [[10, 12], [9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 12 false = [[10], [9, 13], [11, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [9, 13], [11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 12 true = [[11, 13], [9, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[11, 13], [9, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 13 false = [[11], [9, 12], [10, 12]] := rfl
  have hn0_13 : isNormCNF [[11], [9, 12], [10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] 13 true = [[10, 12], [9, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[10, 12], [9, 10, 11]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1063) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1063) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1063) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1062) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1063) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1063)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1064) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1064) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1065) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1065)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1064) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1064) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1065) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1065)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1064) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1064) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1065) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1065)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1066) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1066) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1067) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1067)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1066) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1066) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1067) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1067)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1068) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1068) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1069) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1069)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1071 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]]) 8 :=
  have hn : isNormCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 9 false = [[10, 11], [12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 9 true = [[10, 12, 14], [11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 10 false = [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [12, 14], [9, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 10 true = [[9, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 11 false = [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [13, 14], [9, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 11 true = [[9, 12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 12 false = [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 12 true = [[9, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 13 false = [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 13 true = [[9, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 14 false = [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[10, 12], [11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [11, 13, 14]] 14 true = [[9, 10, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1061) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1021) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1070) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1021)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1061) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1034)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1034) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1070) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1034)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1061) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1045) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1070) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1045)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1061) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1054)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1054) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1070) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1054)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1061) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1061) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1070) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1061)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1072 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1071

theorem s_K5_p_1073 : FcLB (evalCNF [[4, 11, 13], [9, 10, 11], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_905

theorem s_K5_p_1074 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1073

theorem s_K5_p_1075 : FcLB (evalCNF [[9, 11], [3, 12, 14], [9, 12, 13], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1034 s_K5_p_236

theorem s_K5_p_1076 : FcLB (evalCNF [[9, 11], [3, 12, 14], [9, 12, 13], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1075

theorem s_K5_p_1077 : FcLB (evalCNF [[9, 13], [3, 10, 14], [9, 10, 11], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1054 s_K5_p_10

theorem s_K5_p_1078 : FcLB (evalCNF [[9, 13], [3, 10, 14], [9, 10, 11], [4, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1077

theorem s_K5_p_1079 : FcLB (evalCNF [[10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1070 s_K5_p_903

theorem s_K5_p_1080 : FcLB (evalCNF [[3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1079

theorem s_K5_p_1081 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1071

theorem s_K5_p_1082 : FcLB (evalCNF [[3, 10, 12], [9, 10, 11], [9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_903

theorem s_K5_p_1083 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1082

theorem s_K5_p_1084 : FcLB (evalCNF [[9, 10], [4, 13, 14], [9, 12, 13], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1045 s_K5_p_734

theorem s_K5_p_1085 : FcLB (evalCNF [[9, 10], [4, 13, 14], [9, 12, 13], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1084

theorem s_K5_p_1086 : FcLB (evalCNF [[9, 12], [4, 11, 14], [9, 10, 11], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1061 s_K5_p_824

theorem s_K5_p_1087 : FcLB (evalCNF [[9, 12], [4, 11, 14], [9, 10, 11], [3, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1086

theorem s_K5_p_1088 : FcLB (evalCNF [[10, 11], [12, 13], [10, 12, 14], [4, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1021

theorem s_K5_p_1089 : FcLB (evalCNF [[10, 11], [12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1088

theorem s_K5_p_1090 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 3 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [4, 11, 13, 14]] := rfl
  have hr1_3 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 3 true = [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[9, 10, 11], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 4 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] := rfl
  have hn0_4 : isNormCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [3, 10, 12, 14]] = true := rfl
  have hr1_4 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 4 true = [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 9 false = [[10, 11], [12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 9 true = [[3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 10 false = [[9, 11], [3, 12, 14], [9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [3, 12, 14], [9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 10 true = [[9, 12, 13], [4, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 11 false = [[9, 10], [4, 13, 14], [9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [4, 13, 14], [9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 11 true = [[9, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 12 false = [[9, 13], [3, 10, 14], [9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [3, 10, 14], [9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 12 true = [[9, 10, 11], [4, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [4, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 13 false = [[9, 12], [4, 11, 14], [9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [4, 11, 14], [9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 13 true = [[9, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 14 false = [[3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 10, 12], [4, 11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] 14 true = [[9, 10, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [3, 4, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1078)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_1072) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1074) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1083)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_1081) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1083) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1078)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1087) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1087)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1089) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1087) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1076) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1076)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1087) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1085)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1085) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1085)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1087) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1078)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1078) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1078)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1087) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1087) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1080) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1087)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1091 : FcLB (evalCNF [[9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1090

theorem s_K5_p_1092 : FcLB (evalCNF [[1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1091

theorem s_K5_p_1093 : FcLB (evalCNF [[1, 9, 10, 11], [2, 9, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1092

theorem s_K5_p_1094 : FcLB (evalCNF [[1, 9, 10, 11], [2, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1093

theorem s_K5_p_1095 : FcLB (evalCNF [[1, 9, 10, 11], [2, 6, 9, 12, 13], [3, 7, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1094

theorem s_K5_p_1096 : FcLB (evalCNF [[6, 7, 8], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_235

theorem s_K5_p_1097 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1071

theorem s_K5_p_1098 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_906

theorem s_K5_p_1099 : FcLB (evalCNF [[9, 11], [7, 12, 14], [9, 12, 13], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1034 s_K5_p_236

theorem s_K5_p_1100 : FcLB (evalCNF [[9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1099

theorem s_K5_p_1101 : FcLB (evalCNF [[9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1054 s_K5_p_10

theorem s_K5_p_1102 : FcLB (evalCNF [[9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1101

theorem s_K5_p_1103 : FcLB (evalCNF [[10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1070 s_K5_p_903

theorem s_K5_p_1104 : FcLB (evalCNF [[7, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1103

theorem s_K5_p_1105 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1071

theorem s_K5_p_1106 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_908

theorem s_K5_p_1107 : FcLB (evalCNF [[9, 10], [8, 13, 14], [9, 12, 13], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1045 s_K5_p_734

theorem s_K5_p_1108 : FcLB (evalCNF [[9, 10], [8, 13, 14], [9, 12, 13], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1107

theorem s_K5_p_1109 : FcLB (evalCNF [[9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1061 s_K5_p_824

theorem s_K5_p_1110 : FcLB (evalCNF [[9, 12], [8, 11, 14], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1109

theorem s_K5_p_1111 : FcLB (evalCNF [[10, 11], [12, 13], [10, 12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1021

theorem s_K5_p_1112 : FcLB (evalCNF [[10, 11], [12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1111

theorem s_K5_p_1113 : FcLB (evalCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_7 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 true = [[9, 10, 11], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[9, 10, 11], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 9 false = [[10, 11], [12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 9 true = [[7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[9, 10], [8, 13, 14], [9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [8, 13, 14], [9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[9, 13], [7, 10, 14], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[9, 12], [8, 11, 14], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[9, 12], [8, 11, 14], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[7, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 10, 12], [8, 11, 13], [9, 10, 11], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[9, 10, 11], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [7, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1098) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1106)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1106) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1110) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1112) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1110) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1100)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1100) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1100)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1110) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1108) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1108)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1110) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1102) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1102)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1110) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1110) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1104) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1110)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1114 : FcLB (evalCNF [[9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1113

theorem s_K5_p_1115 : FcLB (evalCNF [[1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1114

theorem s_K5_p_1116 : FcLB (evalCNF [[7, 8], [9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_272

theorem s_K5_p_1117 : FcLB (evalCNF [[0, 7, 8], [9, 10, 11], [9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1116 s_K5_p_1113

theorem s_K5_p_1118 : FcLB (evalCNF [[0, 7, 8], [9, 12, 13], [1, 9, 10, 11], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1117

theorem s_K5_p_1119 : FcLB (evalCNF [[6, 8], [9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_477

theorem s_K5_p_1120 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_839

theorem s_K5_p_1121 : FcLB (evalCNF [[10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1021 s_K5_p_441

theorem s_K5_p_1122 : FcLB (evalCNF [[10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1121

theorem s_K5_p_1123 : FcLB (evalCNF [[10, 14], [6, 9, 13], [9, 10, 11], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1054 s_K5_p_76

theorem s_K5_p_1124 : FcLB (evalCNF [[10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1123

theorem s_K5_p_1125 : FcLB (evalCNF [[6, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1109

theorem s_K5_p_1126 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1071

theorem s_K5_p_1127 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_841

theorem s_K5_p_1128 : FcLB (evalCNF [[9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1107

theorem s_K5_p_1129 : FcLB (evalCNF [[10, 12], [8, 11, 13], [9, 10, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1103

theorem s_K5_p_1130 : FcLB (evalCNF [[9, 11], [12, 14], [9, 12, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1034

theorem s_K5_p_1131 : FcLB (evalCNF [[9, 11], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1130

theorem s_K5_p_1132 : FcLB (evalCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 6 false = [[9, 10, 11], [9, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 6 true = [[9, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 8 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 8 true = [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 9 false = [[10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 9 true = [[10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 10 false = [[9, 11], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 10 true = [[6, 9, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 9, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 11 false = [[9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [8, 13, 14], [10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 11 true = [[10, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[10, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 12 false = [[10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[10, 14], [6, 9, 13], [9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 12 true = [[9, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 13 false = [[6, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 9, 12], [8, 11, 14], [9, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 13 true = [[9, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 14 false = [[10, 12], [8, 11, 13], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[10, 12], [8, 11, 13], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]] 14 true = [[9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1097) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1120) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1120)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1127) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1127) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1127) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1127) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1127)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1127) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_8 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1127) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1122)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1122) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1122)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1131) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1128) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1128)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1125) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1124) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1124)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1125) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1125) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1129) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1125)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1133 : FcLB (evalCNF [[0, 6, 8], [9, 10, 11], [10, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1119 s_K5_p_1132

theorem s_K5_p_1134 : FcLB (evalCNF [[0, 6, 8], [10, 12, 14], [1, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1133

theorem s_K5_p_1135 : FcLB (evalCNF [[6, 7], [9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_641

theorem s_K5_p_1136 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_124

theorem s_K5_p_1137 : FcLB (evalCNF [[10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1121

theorem s_K5_p_1138 : FcLB (evalCNF [[6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1101

theorem s_K5_p_1139 : FcLB (evalCNF [[11, 14], [6, 9, 12], [9, 10, 11], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1061 s_K5_p_838

theorem s_K5_p_1140 : FcLB (evalCNF [[11, 14], [6, 9, 12], [9, 10, 11], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1139

theorem s_K5_p_1141 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_125

theorem s_K5_p_1142 : FcLB (evalCNF [[9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1099

theorem s_K5_p_1143 : FcLB (evalCNF [[11, 13], [7, 10, 12], [9, 10, 11], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1070 s_K5_p_905

theorem s_K5_p_1144 : FcLB (evalCNF [[11, 13], [7, 10, 12], [9, 10, 11], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1143

theorem s_K5_p_1145 : FcLB (evalCNF [[9, 10], [13, 14], [9, 12, 13], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1045

theorem s_K5_p_1146 : FcLB (evalCNF [[9, 10], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1145

theorem s_K5_p_1147 : FcLB (evalCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 11 :=
  have hn : isNormCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 6 false = [[9, 10, 11], [9, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr1_6 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 6 true = [[9, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[9, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 7 false = [[9, 10, 11], [10, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[9, 10, 11], [10, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 7 true = [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 9 false = [[10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_9 : isNormCNF [[10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 9 true = [[11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_9 : isNormCNF [[11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 10 false = [[9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[9, 11], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 10 true = [[11, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 11 false = [[9, 10], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[9, 10], [13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 11 true = [[6, 9, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 9, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 12 false = [[6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 9, 13], [7, 10, 14], [9, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 12 true = [[9, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[9, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 13 false = [[11, 14], [6, 9, 12], [9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[11, 14], [6, 9, 12], [9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 13 true = [[9, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[9, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 14 false = [[11, 13], [7, 10, 12], [9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [7, 10, 12], [9, 10, 11], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]] 14 true = [[9, 10, 11], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10, 11], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1105) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1136) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1136)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_K5_p_1126) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1141) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1140) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1137) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1137)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1140) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1142) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1142)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1140) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1140)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1146) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1140) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1138) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1138)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1140) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1140) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1144) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1140)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1148 : FcLB (evalCNF [[0, 6, 7], [9, 10, 11], [11, 13, 14], [6, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1135 s_K5_p_1147

theorem s_K5_p_1149 : FcLB (evalCNF [[0, 6, 7], [11, 13, 14], [1, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1148

theorem s_K5_p_1150 : FcLB (evalCNF [[9, 10, 11], [0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_235

theorem s_K5_p_1151 : FcLB (evalCNF [[8], [12, 13], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1005

theorem s_K5_p_1152 : FcLB (evalCNF [[8, 13], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1153 : FcLB (evalCNF [[12, 13], [8, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1152

theorem s_K5_p_1154 : FcLB (evalCNF [[7], [12, 13], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1009

theorem s_K5_p_1155 : FcLB (evalCNF [[7, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1156 : FcLB (evalCNF [[12, 13], [7, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1155

theorem s_K5_p_1157 : FcLB (evalCNF [[7, 8], [7, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1158 : FcLB (evalCNF [[13], [7, 8], [7, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1157

theorem s_K5_p_1159 : FcLB (evalCNF [[7, 8], [8, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1160 : FcLB (evalCNF [[7, 8], [8, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1159

theorem s_K5_p_1161 : FcLB (evalCNF [[7, 8], [8, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1162 : FcLB (evalCNF [[12], [7, 8], [8, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1161

theorem s_K5_p_1163 : FcLB (evalCNF [[7, 8], [7, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1164 : FcLB (evalCNF [[7, 8], [7, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1163

theorem s_K5_p_1165 : FcLB (evalCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]]) 6 :=
  have hn : isNormCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 7 false = [[8], [12, 13], [12, 14]] := rfl
  have hr1_7 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 7 true = [[12, 13], [8, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 8 false = [[7], [12, 13], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [12, 13], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 8 true = [[12, 13], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 12 false = [[13], [7, 8], [7, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [7, 8], [7, 14]] = true := rfl
  have hr1_12 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 12 true = [[7, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[7, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 13 false = [[12], [7, 8], [8, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [7, 8], [8, 14]] = true := rfl
  have hr1_13 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 13 true = [[7, 8], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[7, 8], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 14 false = [[7, 8], [7, 12], [8, 13], [12, 13]] := rfl
  have hn0_14 : isNormCNF [[7, 8], [7, 12], [8, 13], [12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[7, 8], [12, 13], [7, 12, 14], [8, 13, 14]] 14 true = [[7, 8], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [12, 13]] = true := rfl
  cnf_first_gate (vs := [7, 8, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1153) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1153) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1153) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1153) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1156) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1156) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1156) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1156)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1160) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1160) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1160)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1164) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1164)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1166 : FcLB (evalCNF [[7, 8], [12, 13], [7, 12, 14], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1165

theorem s_K5_p_1167 : FcLB (evalCNF [[7, 8], [12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1166

theorem s_K5_p_1168 : FcLB (evalCNF [[8, 14], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1169 : FcLB (evalCNF [[12, 14], [8, 13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1168

theorem s_K5_p_1170 : FcLB (evalCNF [[6], [12, 14], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1024

theorem s_K5_p_1171 : FcLB (evalCNF [[6, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1172 : FcLB (evalCNF [[12, 14], [6, 12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1171

theorem s_K5_p_1173 : FcLB (evalCNF [[6, 8], [6, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1174 : FcLB (evalCNF [[14], [6, 8], [6, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1173

theorem s_K5_p_1175 : FcLB (evalCNF [[6, 8], [8, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1176 : FcLB (evalCNF [[6, 8], [8, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1175

theorem s_K5_p_1177 : FcLB (evalCNF [[6, 8], [6, 12], [8, 14], [12, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1178 : FcLB (evalCNF [[6], [12, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_280

theorem s_K5_p_1179 : FcLB (evalCNF [[6, 8], [12, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1178

theorem s_K5_p_1180 : FcLB (evalCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]]) 6 :=
  have hn : isNormCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 6 false = [[8], [12, 13], [12, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 6 true = [[12, 14], [8, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 8 false = [[6], [12, 14], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [12, 14], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 8 true = [[12, 14], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[12, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 12 false = [[14], [6, 8], [6, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [6, 8], [6, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 12 true = [[6, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 13 false = [[6, 8], [6, 12], [8, 14], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 8], [6, 12], [8, 14], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 13 true = [[6, 8], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 14 false = [[12], [6, 8], [8, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [6, 8], [8, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] 14 true = [[6, 8], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 8, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1169) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1169) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1169) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1151) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1169) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1169)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1172) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1172) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1172) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1172)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1176) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1176) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1176)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1179) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1179)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1181 : FcLB (evalCNF [[6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1180 s_K5_p_451

theorem s_K5_p_1182 : FcLB (evalCNF [[6, 8], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1181

theorem s_K5_p_1183 : FcLB (evalCNF [[7, 14], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1184 : FcLB (evalCNF [[13, 14], [7, 12, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1183

theorem s_K5_p_1185 : FcLB (evalCNF [[6, 13], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1186 : FcLB (evalCNF [[13, 14], [6, 12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1185

theorem s_K5_p_1187 : FcLB (evalCNF [[6, 7], [6, 13], [7, 14], [13, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1188 : FcLB (evalCNF [[6], [13, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_276

theorem s_K5_p_1189 : FcLB (evalCNF [[6, 7], [13, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1188

theorem s_K5_p_1190 : FcLB (evalCNF [[6, 7], [6, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1191 : FcLB (evalCNF [[14], [6, 7], [6, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1190

theorem s_K5_p_1192 : FcLB (evalCNF [[6, 7], [7, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1193 : FcLB (evalCNF [[6, 7], [7, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1192

theorem s_K5_p_1194 : FcLB (evalCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]]) 6 :=
  have hn : isNormCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 6 false = [[7], [12, 13], [13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 6 true = [[13, 14], [7, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 7 false = [[6], [12, 14], [13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [12, 14], [13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 7 true = [[13, 14], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[13, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 12 false = [[6, 7], [6, 13], [7, 14], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [6, 13], [7, 14], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 12 true = [[6, 7], [13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 13 false = [[14], [6, 7], [6, 12]] := rfl
  have hn0_13 : isNormCNF [[14], [6, 7], [6, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 13 true = [[6, 7], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 14 false = [[13], [6, 7], [7, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [6, 7], [7, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [13, 14], [6, 12, 13], [7, 12, 14]] 14 true = [[6, 7], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1184) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1184) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1184) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1154) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1184) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1184)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1186) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1186) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1170) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1186) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1186)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1189) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1189) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1189)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1191) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1191) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1193) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1193)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1195 : FcLB (evalCNF [[6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]]) 8 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1194 s_K5_p_622

theorem s_K5_p_1196 : FcLB (evalCNF [[6, 7], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1195

theorem s_K5_p_1197 : FcLB (evalCNF [[6, 7, 8], [6, 12, 13], [7, 12, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1195

theorem s_K5_p_1198 : FcLB (evalCNF [[6, 7, 8], [6, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_964

theorem s_K5_p_1199 : FcLB (evalCNF [[6, 7, 8], [6, 12, 13], [8, 13, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1181

theorem s_K5_p_1200 : FcLB (evalCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_967

theorem s_K5_p_1201 : FcLB (evalCNF [[7, 14], [8, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1202 : FcLB (evalCNF [[7, 14], [8, 13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1201

theorem s_K5_p_1203 : FcLB (evalCNF [[6, 13], [8, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1204 : FcLB (evalCNF [[6, 13], [8, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1203

theorem s_K5_p_1205 : FcLB (evalCNF [[6], [7, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_24

theorem s_K5_p_1206 : FcLB (evalCNF [[6, 13], [7, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1205

theorem s_K5_p_1207 : FcLB (evalCNF [[6], [7, 14], [8, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1201

theorem s_K5_p_1208 : FcLB (evalCNF [[6, 7], [7, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1209 : FcLB (evalCNF [[7, 14], [6, 7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1208

theorem s_K5_p_1210 : FcLB (evalCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]]) 6 :=
  have hn : isNormCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 6 false = [[13], [7, 8], [7, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 6 true = [[7, 14], [8, 13, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 7 false = [[14], [6, 8], [6, 13]] := rfl
  have hn0_7 : isNormCNF [[14], [6, 8], [6, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 7 true = [[6, 13], [8, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 13], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 8 false = [[6, 7], [6, 13], [7, 14], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [6, 13], [7, 14], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 8 true = [[6, 13], [7, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 13], [7, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 13 false = [[6], [7, 14], [8, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [7, 14], [8, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 13 true = [[7, 14], [6, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[7, 14], [6, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 14 false = [[7], [6, 13], [8, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [6, 13], [8, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [7, 14], [6, 7, 8], [8, 13, 14]] 14 true = [[6, 13], [6, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[6, 13], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1202) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1202) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1202) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1158) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1202) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1202)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1204) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1204) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1204)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1174) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1204) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1204)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1206) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1187) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1206) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1206)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1207) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1207) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1209) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1209)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1211 : FcLB (evalCNF [[6, 13], [6, 7, 8], [7, 10, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1210 s_K5_p_185

theorem s_K5_p_1212 : FcLB (evalCNF [[6, 13], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1211

theorem s_K5_p_1213 : FcLB (evalCNF [[8, 14], [7, 12, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1201

theorem s_K5_p_1214 : FcLB (evalCNF [[6], [8, 14]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_20

theorem s_K5_p_1215 : FcLB (evalCNF [[6, 12], [8, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1214

theorem s_K5_p_1216 : FcLB (evalCNF [[6, 12], [7, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1217 : FcLB (evalCNF [[6, 12], [7, 12, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1216

theorem s_K5_p_1218 : FcLB (evalCNF [[6, 8], [8, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1219 : FcLB (evalCNF [[8, 14], [6, 7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1218

theorem s_K5_p_1220 : FcLB (evalCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]]) 6 :=
  have hn : isNormCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 6 false = [[12], [7, 8], [8, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 6 true = [[8, 14], [7, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 7 false = [[6, 8], [6, 12], [8, 14], [12, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [6, 12], [8, 14], [12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 7 true = [[6, 12], [8, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 12], [8, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 8 false = [[14], [6, 7], [6, 12]] := rfl
  have hn0_8 : isNormCNF [[14], [6, 7], [6, 12]] = true := rfl
  have hr1_8 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 8 true = [[6, 12], [7, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 12], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 12 false = [[6], [7, 14], [8, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [7, 14], [8, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 12 true = [[8, 14], [6, 7, 8]] := rfl
  have hn1_12 : isNormCNF [[8, 14], [6, 7, 8]] = true := rfl
  have hr0_14 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 14 false = [[8], [6, 12], [7, 12]] := rfl
  have hn0_14 : isNormCNF [[8], [6, 12], [7, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 12], [8, 14], [6, 7, 8], [7, 12, 14]] 14 true = [[6, 12], [6, 7, 8]] := rfl
  have hn1_14 : isNormCNF [[6, 12], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1213) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1213) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1213) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1162) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1213) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1215) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1215) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1177) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1215) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1215)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1191) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1191) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1217) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1191) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1191) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1217) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1217)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1207) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1207) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1219) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1219)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1221 : FcLB (evalCNF [[6, 12], [6, 7, 8], [7, 12, 14], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1220 s_K5_p_873

theorem s_K5_p_1222 : FcLB (evalCNF [[6, 12], [6, 7, 8], [8, 11, 14], [7, 10, 12, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1221

theorem s_K5_p_1223 : FcLB (evalCNF [[7, 8], [7, 12], [8, 13], [12, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_1224 : FcLB (evalCNF [[7], [8, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_54

theorem s_K5_p_1225 : FcLB (evalCNF [[7, 12], [8, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1224

theorem s_K5_p_1226 : FcLB (evalCNF [[12], [6, 8], [8, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1175

theorem s_K5_p_1227 : FcLB (evalCNF [[8, 13], [6, 12, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1203

theorem s_K5_p_1228 : FcLB (evalCNF [[13], [6, 7], [7, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1192

theorem s_K5_p_1229 : FcLB (evalCNF [[7, 12], [6, 12, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1216

theorem s_K5_p_1230 : FcLB (evalCNF [[7], [6, 13], [8, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1203

theorem s_K5_p_1231 : FcLB (evalCNF [[8, 13], [6, 7, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1175

theorem s_K5_p_1232 : FcLB (evalCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]]) 6 :=
  have hn : isNormCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 6 false = [[7, 8], [7, 12], [8, 13], [12, 13]] := rfl
  have hr1_6 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 6 true = [[7, 12], [8, 13]] := rfl
  have hr0_7 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 7 false = [[12], [6, 8], [8, 13]] := rfl
  have hn0_7 : isNormCNF [[12], [6, 8], [8, 13]] = true := rfl
  have hr1_7 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 7 true = [[8, 13], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 13], [6, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 8 false = [[13], [6, 7], [7, 12]] := rfl
  have hn0_8 : isNormCNF [[13], [6, 7], [7, 12]] = true := rfl
  have hr1_8 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 8 true = [[7, 12], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 12], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 12 false = [[7], [6, 13], [8, 13]] := rfl
  have hn0_12 : isNormCNF [[7], [6, 13], [8, 13]] = true := rfl
  have hr1_12 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 12 true = [[8, 13], [6, 7, 8]] := rfl
  have hn1_12 : isNormCNF [[8, 13], [6, 7, 8]] = true := rfl
  have hr0_13 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 13 false = [[8], [6, 12], [7, 12]] := rfl
  have hn0_13 : isNormCNF [[8], [6, 12], [7, 12]] = true := rfl
  have hr1_13 : restrictCNF [[7, 12], [8, 13], [6, 7, 8], [6, 12, 13]] 13 true = [[7, 12], [6, 7, 8]] := rfl
  have hn1_13 : isNormCNF [[7, 12], [6, 7, 8]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1225) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1225) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1225) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1225)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1223) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1225) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1225)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1226) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1226) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1227) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1226) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1226) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1227) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1226) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1226) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1227) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1227)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1228) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1228) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1229) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1228) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1228) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1229) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1229)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1230) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1230) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1231) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1231)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_1233 : FcLB (evalCNF [[7, 12], [6, 7, 8], [6, 12, 13], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1232 s_K5_p_962

theorem s_K5_p_1234 : FcLB (evalCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1233

theorem s_K5_p_1235 : FcLB (evalCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 6 false = [[7, 8], [12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_6 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 6 true = [[7, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 false = [[6, 8], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6, 8], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 7 true = [[6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 false = [[6, 7], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[6, 7], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 8 true = [[6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 false = [[6, 7, 8], [6, 12, 13], [7, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[6, 7, 8], [6, 12, 13], [7, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 10 true = [[6, 7, 8], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 false = [[6, 7, 8], [6, 12, 13], [8, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 7, 8], [6, 12, 13], [8, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 11 true = [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 false = [[6, 13], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [6, 7, 8], [7, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 12 true = [[6, 7, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 false = [[6, 12], [6, 7, 8], [8, 11, 14], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [6, 7, 8], [8, 11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 13 true = [[6, 7, 8], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7, 8], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 false = [[6, 7, 8], [6, 12, 13], [7, 10, 12], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]] 14 true = [[6, 7, 8], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7, 8], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_1182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km4 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1222) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1167) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km2_d1 hn hr0_10 rfl (le_of_ble rfl) s_K5_p_1197) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1222) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1182)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1182) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1182)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_K5_p_1199) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1222) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1196)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1196) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1196)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1198) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1198) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1198) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_K5_p_1197) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1198) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1200) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1200) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d1 hn hr0_11 rfl (le_of_ble rfl) s_K5_p_1199) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1200) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1222) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1212) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1212)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1222) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1222) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1234) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1222)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_1236 : FcLB (evalCNF [[6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1235

theorem s_K5_p_1237 : FcLB (evalCNF [[0, 6, 7, 8], [6, 9, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1236

theorem s_K5_p_1238 : FcLB (evalCNF [[10, 11], [6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_477

theorem s_K5_p_1239 : FcLB (evalCNF [[1, 10, 11], [6, 7, 8], [6, 12, 13], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1238 s_K5_p_1235

theorem s_K5_p_1240 : FcLB (evalCNF [[1, 10, 11], [6, 12, 13], [0, 6, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1239

theorem s_K5_p_1241 : FcLB (evalCNF [[9, 11], [6, 7, 8], [7, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_272

theorem s_K5_p_1242 : FcLB (evalCNF [[7, 8], [7, 12, 14], [8, 13, 14], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1165 s_K5_p_246

theorem s_K5_p_1243 : FcLB (evalCNF [[7, 8], [7, 12, 14], [9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1242

theorem s_K5_p_1244 : FcLB (evalCNF [[6, 8], [12, 14], [6, 12, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1180

theorem s_K5_p_1245 : FcLB (evalCNF [[6, 8], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1244

theorem s_K5_p_1246 : FcLB (evalCNF [[6, 7], [7, 12, 14], [11, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1195

theorem s_K5_p_1247 : FcLB (evalCNF [[6, 7, 8], [7, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1242

theorem s_K5_p_1248 : FcLB (evalCNF [[6, 7, 8], [7, 12, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_887

theorem s_K5_p_1249 : FcLB (evalCNF [[7, 14], [6, 7, 8], [6, 9, 13], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1210 s_K5_p_198

end FcKernel.Certs
