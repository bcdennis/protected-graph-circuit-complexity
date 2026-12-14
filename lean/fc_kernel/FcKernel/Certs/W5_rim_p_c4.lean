import FcKernel.CertHelpers
import FcKernel.Certs.W5_rim_p_c0
import FcKernel.Certs.W5_rim_p_c1
import FcKernel.Certs.W5_rim_p_c2
import FcKernel.Certs.W5_rim_p_c3

namespace FcKernel.Certs

theorem s_W5_rim_p_1000 : FcLB (evalCNF [[7], [5, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_585

theorem s_W5_rim_p_1001 : FcLB (evalCNF [[2, 7], [5, 13]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1000

theorem s_W5_rim_p_1002 : FcLB (evalCNF [[6], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1001

theorem s_W5_rim_p_1003 : FcLB (evalCNF [[7], [1, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_1004 : FcLB (evalCNF [[1, 6], [2, 7]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1003

theorem s_W5_rim_p_1005 : FcLB (evalCNF [[13], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1004

theorem s_W5_rim_p_1006 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_W5_rim_p_1007 : FcLB (evalCNF [[2, 7]]) 1 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1006

theorem s_W5_rim_p_1008 : FcLB (evalCNF [[13], [2, 7]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1007

theorem s_W5_rim_p_1009 : FcLB (evalCNF [[6], [13], [2, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1008

theorem s_W5_rim_p_1010 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_998 s_W5_rim_p_999 s_W5_rim_p_1002 s_W5_rim_p_1005 s_W5_rim_p_1009

theorem s_W5_rim_p_1011 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1010

theorem s_W5_rim_p_1012 : FcLB (evalCNF [[13], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_992

theorem s_W5_rim_p_1013 : FcLB (evalCNF [[7], [5, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_573

theorem s_W5_rim_p_1014 : FcLB (evalCNF [[2, 7], [5, 13]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1013

theorem s_W5_rim_p_1015 : FcLB (evalCNF [[6], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1014

theorem s_W5_rim_p_1016 : FcLB (evalCNF [[6], [2, 7]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1007

theorem s_W5_rim_p_1017 : FcLB (evalCNF [[6], [13], [2, 7]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1016

theorem s_W5_rim_p_1018 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_999 s_W5_rim_p_998 s_W5_rim_p_1012 s_W5_rim_p_1015 s_W5_rim_p_1017

theorem s_W5_rim_p_1019 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1018

theorem s_W5_rim_p_1020 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1019

theorem s_W5_rim_p_1021 : FcLB (evalCNF [[2], [1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_591

theorem s_W5_rim_p_1022 : FcLB (evalCNF [[2], [5, 13], [9, 10], [10, 11], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_565

theorem s_W5_rim_p_1023 : FcLB (evalCNF [[2, 7], [5, 13], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1024 : FcLB (evalCNF [[2, 7], [5, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1023

theorem s_W5_rim_p_1025 : FcLB (evalCNF [[5], [2, 7], [9, 10], [10, 11], [7, 9, 11]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_979

theorem s_W5_rim_p_1026 : FcLB (evalCNF [[2], [5, 13]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_573

theorem s_W5_rim_p_1027 : FcLB (evalCNF [[2, 7], [5, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1026

theorem s_W5_rim_p_1028 : FcLB (evalCNF [[10], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1027

theorem s_W5_rim_p_1029 : FcLB (evalCNF [[2, 7], [5, 13], [9, 10]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1028

theorem s_W5_rim_p_1030 : FcLB (evalCNF [[2, 7], [5, 13], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1031 : FcLB (evalCNF [[10], [2, 7], [5, 13], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1030

theorem s_W5_rim_p_1032 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_434

theorem s_W5_rim_p_1033 : FcLB (evalCNF [[2, 7], [9, 10], [10, 11], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1032

theorem s_W5_rim_p_1034 : FcLB (evalCNF [[9, 10], [10, 11], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_989

theorem s_W5_rim_p_1035 : FcLB (evalCNF [[5, 13], [9, 10], [10, 11], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1034

theorem s_W5_rim_p_1036 : FcLB (evalCNF [[9], [2, 7], [5, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1001

theorem s_W5_rim_p_1037 : FcLB (evalCNF [[9], [11], [2, 7], [5, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1036

theorem s_W5_rim_p_1038 : FcLB (evalCNF [[10], [2, 7], [5, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1023

theorem s_W5_rim_p_1039 : FcLB (evalCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 2 false = [[7], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 2 true = [[5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 5 false = [[13], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[13], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 5 true = [[2, 7], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 7], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 7 false = [[2], [5, 13], [9, 10], [10, 11], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [5, 13], [9, 10], [10, 11], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 7 true = [[5, 13], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 9 false = [[10], [2, 7], [5, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [2, 7], [5, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 9 true = [[2, 7], [5, 13], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 10 false = [[9], [11], [2, 7], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [2, 7], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 10 true = [[2, 7], [5, 13], [7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 7], [5, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 11 false = [[10], [2, 7], [5, 13], [7, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 11 true = [[2, 7], [5, 13], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [5, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 13 false = [[5], [2, 7], [9, 10], [10, 11], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [2, 7], [9, 10], [10, 11], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] 13 true = [[2, 7], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 5, 7, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1035)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1035)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1033)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1022)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024) (fg_km6 hn hn1_9 hr1_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1037 rfl (le_of_ble rfl) s_W5_rim_p_1024) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km6 hn hn1_9 hr1_9 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1029 rfl (le_of_ble rfl) s_W5_rim_p_1031)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1038) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km6 hn hn0_10 hr0_10 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1029 rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1024)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1031) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1025)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1040 : FcLB (evalCNF [[1], [2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1039

theorem s_W5_rim_p_1041 : FcLB (evalCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_996

theorem s_W5_rim_p_1042 : FcLB (evalCNF [[2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1039

theorem s_W5_rim_p_1043 : FcLB (evalCNF [[1, 6], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_591

theorem s_W5_rim_p_1044 : FcLB (evalCNF [[1, 6], [5, 13], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1045 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1046 : FcLB (evalCNF [[7], [1, 6], [5, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_587

theorem s_W5_rim_p_1047 : FcLB (evalCNF [[2, 7]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_897

theorem s_W5_rim_p_1048 : FcLB (evalCNF [[6], [2, 7]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1047

theorem s_W5_rim_p_1049 : FcLB (evalCNF [[1, 6], [2, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1048

theorem s_W5_rim_p_1050 : FcLB (evalCNF [[13], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1049

theorem s_W5_rim_p_1051 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1044 s_W5_rim_p_1045 s_W5_rim_p_1046 s_W5_rim_p_1050 s_W5_rim_p_270

theorem s_W5_rim_p_1052 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1051

theorem s_W5_rim_p_1053 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1052

theorem s_W5_rim_p_1054 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1051

theorem s_W5_rim_p_1055 : FcLB (evalCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 9, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1054

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1056 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 1 false = [[6], [2, 7], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 1 true = [[2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 2 false = [[7], [1, 6], [5, 13], [9, 10], [10, 11]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 2 true = [[1, 6], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] := rfl
  have hr0_5 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 5 false = [[13], [1, 6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[13], [1, 6], [2, 7], [9, 10], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 5 true = [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 6 false = [[1], [2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [5, 13], [9, 10], [10, 11], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 6 true = [[2, 7], [5, 13], [9, 10], [10, 11]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 7 false = [[2], [1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [5, 13], [9, 10], [10, 11], [6, 9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 7 true = [[1, 6], [5, 13], [9, 10], [10, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [5, 13], [9, 10], [10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 9 false = [[10], [1, 6], [2, 7], [5, 13], [6, 7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 9 true = [[1, 6], [2, 7], [5, 13], [10, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [5, 13], [10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 10 false = [[9], [11], [1, 6], [2, 7], [5, 13]] := rfl
  have hn0_10 : isNormCNF [[9], [11], [1, 6], [2, 7], [5, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 10 true = [[1, 6], [2, 7], [5, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [2, 7], [5, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 11 false = [[10], [1, 6], [2, 7], [5, 13], [6, 7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [1, 6], [2, 7], [5, 13], [6, 7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 11 true = [[1, 6], [2, 7], [5, 13], [9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [5, 13], [9, 10]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 13 false = [[5], [1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[5], [1, 6], [2, 7], [9, 10], [10, 11], [6, 7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [5, 13], [9, 10], [10, 11], [6, 7, 9, 11, 13]] 13 true = [[1, 6], [2, 7], [9, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [9, 10], [10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 7, 9, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1042)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km3 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1042)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km3 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km3 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1043)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km3 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1041)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1041)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km3 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1040)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1021)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_9 hr1_9 hr0_10 hr0_9 rfl (Or.inr ⟨rfl, hn0_10, rfl⟩) (Or.inr ⟨rfl, hn1_9, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1052) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_9 hr1_9 hr1_11 hr0_9 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn1_9, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1011)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1053) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_10 hr0_10 hr1_11 hr1_10 rfl (Or.inr ⟨rfl, hn1_11, rfl⟩) (Or.inr ⟨rfl, hn0_10, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1054) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1020)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1055) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_997)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1057 : FcLB (evalCNF [[1, 6], [2, 7], [5, 13], [10, 11], [3, 9, 10], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1056

theorem s_W5_rim_p_1058 : FcLB (evalCNF [[3, 10], [5, 12], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1059 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_W5_rim_p_1060 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1059

theorem s_W5_rim_p_1061 : FcLB (evalCNF [[12], [3, 10]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1060

theorem s_W5_rim_p_1062 : FcLB (evalCNF [[3, 10], [5, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1061

theorem s_W5_rim_p_1063 : FcLB (evalCNF [[11], [3, 10], [5, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1062

theorem s_W5_rim_p_1064 : FcLB (evalCNF [[3, 10], [5, 12], [6, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_762 s_W5_rim_p_1058 s_W5_rim_p_766 s_W5_rim_p_1063 s_W5_rim_p_773

theorem s_W5_rim_p_1065 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1064

theorem s_W5_rim_p_1066 : FcLB (evalCNF [[3], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_777

theorem s_W5_rim_p_1067 : FcLB (evalCNF [[1, 6], [3, 10], [5, 13], [10, 11], [6, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_788

theorem s_W5_rim_p_1068 : FcLB (evalCNF [[3, 10], [10, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1069 : FcLB (evalCNF [[6], [3, 10], [10, 12], [12, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1068

theorem s_W5_rim_p_1070 : FcLB (evalCNF [[3, 10], [6, 13], [10, 12], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1071 : FcLB (evalCNF [[1, 6], [3, 10], [6, 13], [10, 12], [12, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1069 s_W5_rim_p_1070

theorem s_W5_rim_p_1072 : FcLB (evalCNF [[1, 6], [3, 10], [6, 13], [10, 12], [5, 12, 13]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1071

theorem s_W5_rim_p_1073 : FcLB (evalCNF [[3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_801

theorem s_W5_rim_p_1074 : FcLB (evalCNF [[1, 6], [3, 10], [6, 11, 13], [10, 11, 12]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1075 : FcLB (evalCNF [[3, 10], [11, 13], [5, 12, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_804

theorem s_W5_rim_p_1076 : FcLB (evalCNF [[1], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1075

theorem s_W5_rim_p_1077 : FcLB (evalCNF [[1, 6], [3, 10], [12, 13], [6, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_808

theorem s_W5_rim_p_1078 : FcLB (evalCNF [[3, 10], [12, 13], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1079 : FcLB (evalCNF [[3, 10], [5, 12, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1078

theorem s_W5_rim_p_1080 : FcLB (evalCNF [[6], [3, 10], [5, 12, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1079

theorem s_W5_rim_p_1081 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 1 false = [[6], [3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 1 true = [[3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 3 false = [[10], [1, 6], [5, 12, 13], [6, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [1, 6], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 3 true = [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 5 false = [[1, 6], [3, 10], [12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [3, 10], [12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 5 true = [[1, 6], [3, 10], [6, 11, 13], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [3, 10], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 6 false = [[1], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 10], [11, 13], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 6 true = [[3, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[3, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 10 false = [[3], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [1, 6], [11, 12], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 10 true = [[1, 6], [5, 12, 13], [6, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12, 13], [6, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 11 false = [[1, 6], [3, 10], [6, 13], [10, 12], [5, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [3, 10], [6, 13], [10, 12], [5, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 11 true = [[1, 6], [3, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 12 false = [[1, 6], [3, 10], [5, 13], [10, 11], [6, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 6], [3, 10], [5, 13], [10, 11], [6, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 12 true = [[1, 6], [3, 10], [6, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 10], [6, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 13 false = [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]] := rfl
  have hr1_13 : restrictCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] 13 true = [[1, 6], [3, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [3, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1080) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1073)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_798) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_815) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_798)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1074)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1074)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1074)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1077) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1076) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1066) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1072) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1067) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1065)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1082 : FcLB (evalCNF [[1, 6], [5, 13], [10, 11], [3, 9, 10], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_591

theorem s_W5_rim_p_1083 : FcLB (evalCNF [[3, 10], [6, 11], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1084 : FcLB (evalCNF [[3, 10], [5, 12], [10, 11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1085 : FcLB (evalCNF [[3, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_707

theorem s_W5_rim_p_1086 : FcLB (evalCNF [[12], [3, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1085

theorem s_W5_rim_p_1087 : FcLB (evalCNF [[3, 10], [5, 12]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_711

theorem s_W5_rim_p_1088 : FcLB (evalCNF [[11], [3, 10], [5, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1087

theorem s_W5_rim_p_1089 : FcLB (evalCNF [[3, 10]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_224

theorem s_W5_rim_p_1090 : FcLB (evalCNF [[11], [3, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1089

theorem s_W5_rim_p_1091 : FcLB (evalCNF [[11], [12], [3, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1090

theorem s_W5_rim_p_1092 : FcLB (evalCNF [[3, 10], [5, 12], [6, 11], [10, 11, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1083 s_W5_rim_p_1084 s_W5_rim_p_1086 s_W5_rim_p_1088 s_W5_rim_p_1091

theorem s_W5_rim_p_1093 : FcLB (evalCNF [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1092

theorem s_W5_rim_p_1094 : FcLB (evalCNF [[10, 11], [3, 9, 10], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_582

theorem s_W5_rim_p_1095 : FcLB (evalCNF [[1, 6], [10, 11], [3, 9, 10], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1094

theorem s_W5_rim_p_1096 : FcLB (evalCNF [[5], [1, 6], [10, 11], [3, 9, 10], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1095

theorem s_W5_rim_p_1097 : FcLB (evalCNF [[3, 9], [11, 12], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1098 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1099 : FcLB (evalCNF [[3, 9], [11, 12]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_691

theorem s_W5_rim_p_1100 : FcLB (evalCNF [[6], [3, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1099

theorem s_W5_rim_p_1101 : FcLB (evalCNF [[1, 6], [3, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_694

theorem s_W5_rim_p_1102 : FcLB (evalCNF [[11], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1101

theorem s_W5_rim_p_1103 : FcLB (evalCNF [[3, 9]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_387

theorem s_W5_rim_p_1104 : FcLB (evalCNF [[11], [3, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1103

theorem s_W5_rim_p_1105 : FcLB (evalCNF [[6], [11], [3, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1104

theorem s_W5_rim_p_1106 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [6, 9, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1097 s_W5_rim_p_1098 s_W5_rim_p_1100 s_W5_rim_p_1102 s_W5_rim_p_1105

theorem s_W5_rim_p_1107 : FcLB (evalCNF [[1, 6], [3, 9], [5, 12], [11, 12], [6, 9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1106

theorem s_W5_rim_p_1108 : FcLB (evalCNF [[1, 6], [5, 12], [6, 9], [10, 12], [3, 9, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_821

theorem s_W5_rim_p_1109 : FcLB (evalCNF [[9, 11], [10, 11], [3, 9, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_683

theorem s_W5_rim_p_1110 : FcLB (evalCNF [[9, 11], [3, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1109

theorem s_W5_rim_p_1111 : FcLB (evalCNF [[3, 9, 10], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1110

theorem s_W5_rim_p_1112 : FcLB (evalCNF [[1, 6], [3, 9, 10], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1111

theorem s_W5_rim_p_1113 : FcLB (evalCNF [[9, 11], [10, 11], [3, 9, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_723

theorem s_W5_rim_p_1114 : FcLB (evalCNF [[10, 11], [3, 9, 10], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1113

theorem s_W5_rim_p_1115 : FcLB (evalCNF [[3, 9, 10], [6, 9, 11], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1114

theorem s_W5_rim_p_1116 : FcLB (evalCNF [[5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1115

theorem s_W5_rim_p_1117 : FcLB (evalCNF [[9, 11], [3, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_441

theorem s_W5_rim_p_1118 : FcLB (evalCNF [[5, 12], [9, 11], [3, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1117

theorem s_W5_rim_p_1119 : FcLB (evalCNF [[1], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1118

theorem s_W5_rim_p_1120 : FcLB (evalCNF [[5, 12], [3, 9, 10], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_739

theorem s_W5_rim_p_1121 : FcLB (evalCNF [[6], [5, 12], [3, 9, 10], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1120

theorem s_W5_rim_p_1122 : FcLB (evalCNF [[1, 6], [3, 9, 10], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_736

theorem s_W5_rim_p_1123 : FcLB (evalCNF [[12], [1, 6], [3, 9, 10], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1122

theorem s_W5_rim_p_1124 : FcLB (evalCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]]) 10 :=
  have hn : isNormCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 1 false = [[6], [5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 1 true = [[5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_1 : isNormCNF [[5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 3 false = [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_3 : isNormCNF [[1, 6], [5, 12], [9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 3 true = [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [5, 12], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 5 false = [[12], [1, 6], [3, 9, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[12], [1, 6], [3, 9, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 5 true = [[1, 6], [3, 9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 6 false = [[1], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [5, 12], [9, 11], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 6 true = [[5, 12], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[5, 12], [3, 9, 10], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 9 false = [[1, 6], [3, 10], [5, 12], [6, 11], [10, 11, 12]] := rfl
  have hr1_9 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 9 true = [[1, 6], [5, 12], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 12], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 10 false = [[1, 6], [3, 9], [5, 12], [11, 12], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[1, 6], [3, 9], [5, 12], [11, 12], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 10 true = [[1, 6], [5, 12], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 11 false = [[1, 6], [5, 12], [6, 9], [10, 12], [3, 9, 10]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [5, 12], [6, 9], [10, 12], [3, 9, 10]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 11 true = [[1, 6], [5, 12], [3, 9, 10]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [5, 12], [3, 9, 10]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 12 false = [[5], [1, 6], [10, 11], [3, 9, 10], [6, 9, 11]] := rfl
  have hn0_12 : isNormCNF [[5], [1, 6], [10, 11], [3, 9, 10], [6, 9, 11]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] 12 true = [[1, 6], [3, 9, 10], [6, 9, 11]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 9, 10], [6, 9, 11]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 9, 10, 11, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1121) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1116)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_823)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_823)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_826) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_823)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1123) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1112) (fg_km1_d1 hn hr1_5 rfl (le_of_ble rfl) s_W5_rim_p_1112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1119) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1093)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1107)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1096) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1108)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1125 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [9, 11, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_828

theorem s_W5_rim_p_1126 : FcLB (evalCNF [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1125

theorem s_W5_rim_p_1127 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1128 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1127

theorem s_W5_rim_p_1129 : FcLB (evalCNF [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_833

theorem s_W5_rim_p_1130 : FcLB (evalCNF [[3, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1059

theorem s_W5_rim_p_1131 : FcLB (evalCNF [[1], [3, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1130

theorem s_W5_rim_p_1132 : FcLB (evalCNF [[1, 6], [3, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1131

theorem s_W5_rim_p_1133 : FcLB (evalCNF [[12], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1132

theorem s_W5_rim_p_1134 : FcLB (evalCNF [[1, 6], [3, 9], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1133

theorem s_W5_rim_p_1135 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1136 : FcLB (evalCNF [[12], [1, 6], [3, 9], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1135

theorem s_W5_rim_p_1137 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_844

theorem s_W5_rim_p_1138 : FcLB (evalCNF [[6], [3, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1103

theorem s_W5_rim_p_1139 : FcLB (evalCNF [[1, 6], [3, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1138

theorem s_W5_rim_p_1140 : FcLB (evalCNF [[13], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1139

theorem s_W5_rim_p_1141 : FcLB (evalCNF [[11], [13], [1, 6], [3, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1140

theorem s_W5_rim_p_1142 : FcLB (evalCNF [[12], [1, 6], [3, 9], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1127

theorem s_W5_rim_p_1143 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 false = [[6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 true = [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 3 false = [[9], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 3 true = [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 false = [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 false = [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 false = [[12], [1, 6], [3, 9], [6, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 true = [[1, 6], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 false = [[11], [13], [1, 6], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 true = [[1, 6], [3, 9], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 9], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 false = [[12], [1, 6], [3, 9], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 6], [3, 9], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 true = [[1, 6], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1134 rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1136) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1134 rfl (le_of_ble rfl) s_W5_rim_p_1136)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1142) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1141 rfl (le_of_ble rfl) s_W5_rim_p_1128) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1128)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1144 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [5, 12, 13], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1143

theorem s_W5_rim_p_1145 : FcLB (evalCNF [[12, 13], [3, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_424 s_W5_rim_p_425

theorem s_W5_rim_p_1146 : FcLB (evalCNF [[3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1145

theorem s_W5_rim_p_1147 : FcLB (evalCNF [[1], [3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1146

theorem s_W5_rim_p_1148 : FcLB (evalCNF [[12, 13], [3, 9, 10], [9, 11, 13], [10, 11, 12]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_860 s_W5_rim_p_861

theorem s_W5_rim_p_1149 : FcLB (evalCNF [[12, 13], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1148

theorem s_W5_rim_p_1150 : FcLB (evalCNF [[3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1149

theorem s_W5_rim_p_1151 : FcLB (evalCNF [[3, 9, 10], [9, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_394

theorem s_W5_rim_p_1152 : FcLB (evalCNF [[3, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1151

theorem s_W5_rim_p_1153 : FcLB (evalCNF [[1, 6], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1152

theorem s_W5_rim_p_1154 : FcLB (evalCNF [[9, 13], [10, 12], [12, 13], [3, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1155 : FcLB (evalCNF [[9, 13], [10, 12], [3, 9, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1156 : FcLB (evalCNF [[9, 13], [10, 12], [3, 9, 10], [5, 12, 13]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_1154 s_W5_rim_p_1155

theorem s_W5_rim_p_1157 : FcLB (evalCNF [[10, 12], [3, 9, 10], [5, 12, 13], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1156

theorem s_W5_rim_p_1158 : FcLB (evalCNF [[1, 6], [10, 12], [3, 9, 10], [5, 12, 13], [6, 9, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1157

theorem s_W5_rim_p_1159 : FcLB (evalCNF [[1, 6], [12, 13], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1149

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1160 : FcLB (evalCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 1 false = [[6], [3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 1 true = [[3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 3 false = [[1, 6], [9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 3 true = [[1, 6], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 5 false = [[1, 6], [12, 13], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 6], [12, 13], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 5 true = [[1, 6], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[1, 6], [3, 9, 10], [10, 11, 12], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 6 false = [[1], [3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 9, 10], [5, 12, 13], [9, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 6 true = [[3, 9, 10], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_6 : isNormCNF [[3, 9, 10], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 9 false = [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] := rfl
  have hn0_9 : isNormCNF [[1, 6], [3, 10], [5, 12, 13], [6, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 9 true = [[1, 6], [5, 12, 13], [10, 11, 12]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [5, 12, 13], [10, 11, 12]] = true := rfl
  have hr0_10 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 10 false = [[1, 6], [3, 9], [11, 12], [5, 12, 13], [6, 9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 6], [3, 9], [11, 12], [5, 12, 13], [6, 9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 10 true = [[1, 6], [5, 12, 13], [6, 9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[1, 6], [5, 12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 11 false = [[1, 6], [10, 12], [3, 9, 10], [5, 12, 13], [6, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 6], [10, 12], [3, 9, 10], [5, 12, 13], [6, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 11 true = [[1, 6], [3, 9, 10], [5, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 9, 10], [5, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 12 false = [[1, 6], [5, 13], [10, 11], [3, 9, 10], [6, 9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 6], [5, 13], [10, 11], [3, 9, 10], [6, 9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 12 true = [[1, 6], [3, 9, 10], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 9, 10], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 13 false = [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 6], [5, 12], [3, 9, 10], [6, 9, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]] 13 true = [[1, 6], [3, 9, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [3, 9, 10], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 5, 6, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km4 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km4 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1150)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_884) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_867) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_867)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km4 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_W5_rim_p_1159) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km4 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km4 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1147) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1081)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1144) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1158) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1082) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1124)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1161 : FcLB (evalCNF [[2], [1, 6], [3, 9, 10], [5, 12, 13], [10, 11, 12], [6, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1160

theorem s_W5_rim_p_1162 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1098

theorem s_W5_rim_p_1163 : FcLB (evalCNF [[3], [1, 6]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_310

theorem s_W5_rim_p_1164 : FcLB (evalCNF [[1, 6], [3, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1163

theorem s_W5_rim_p_1165 : FcLB (evalCNF [[12], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1164

theorem s_W5_rim_p_1166 : FcLB (evalCNF [[1, 6], [3, 9], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1165

theorem s_W5_rim_p_1167 : FcLB (evalCNF [[1, 6], [3, 9], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1168 : FcLB (evalCNF [[12], [1, 6], [3, 9], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1167

theorem s_W5_rim_p_1169 : FcLB (evalCNF [[9], [1, 6]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_268

theorem s_W5_rim_p_1170 : FcLB (evalCNF [[1, 6], [3, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1169

theorem s_W5_rim_p_1171 : FcLB (evalCNF [[13], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1170

theorem s_W5_rim_p_1172 : FcLB (evalCNF [[11], [13], [1, 6], [3, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1171

theorem s_W5_rim_p_1173 : FcLB (evalCNF [[12], [1, 6], [3, 9], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1098

theorem s_W5_rim_p_1174 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 false = [[6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 1 true = [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 3 false = [[9], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 3 true = [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 false = [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 6 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 false = [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 9 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 false = [[12], [1, 6], [3, 9], [6, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 11 true = [[1, 6], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 false = [[11], [13], [1, 6], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 12 true = [[1, 6], [3, 9], [6, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [3, 9], [6, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 false = [[12], [1, 6], [3, 9], [6, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 6], [3, 9], [6, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] 13 true = [[1, 6], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1173) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1137)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km4 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1173) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_843)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1173) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1126)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1173) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1129)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1166 rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1168) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1173) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1166 rfl (le_of_ble rfl) s_W5_rim_p_1168)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1173) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1172 rfl (le_of_ble rfl) s_W5_rim_p_1162) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1162)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1175 : FcLB (evalCNF [[2], [1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1174

theorem s_W5_rim_p_1176 : FcLB (evalCNF [[2, 7], [3, 9], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1177 : FcLB (evalCNF [[1, 6], [3, 9], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1178 : FcLB (evalCNF [[9], [2, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1007

theorem s_W5_rim_p_1179 : FcLB (evalCNF [[2, 7], [3, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1178

theorem s_W5_rim_p_1180 : FcLB (evalCNF [[6], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1179

theorem s_W5_rim_p_1181 : FcLB (evalCNF [[7], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1101

theorem s_W5_rim_p_1182 : FcLB (evalCNF [[7], [3, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1103

theorem s_W5_rim_p_1183 : FcLB (evalCNF [[6], [7], [3, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1182

theorem s_W5_rim_p_1184 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1176 s_W5_rim_p_1177 s_W5_rim_p_1180 s_W5_rim_p_1181 s_W5_rim_p_1183

theorem s_W5_rim_p_1185 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1184

theorem s_W5_rim_p_1186 : FcLB (evalCNF [[7], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1170

theorem s_W5_rim_p_1187 : FcLB (evalCNF [[9], [2, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1047

theorem s_W5_rim_p_1188 : FcLB (evalCNF [[2, 7], [3, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1187

theorem s_W5_rim_p_1189 : FcLB (evalCNF [[6], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1188

theorem s_W5_rim_p_1190 : FcLB (evalCNF [[6], [7], [3, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1138

theorem s_W5_rim_p_1191 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1177 s_W5_rim_p_1176 s_W5_rim_p_1186 s_W5_rim_p_1189 s_W5_rim_p_1190

theorem s_W5_rim_p_1192 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1191

theorem s_W5_rim_p_1193 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1192

theorem s_W5_rim_p_1194 : FcLB (evalCNF [[2, 7], [11, 12], [12, 13], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_160

theorem s_W5_rim_p_1195 : FcLB (evalCNF [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1194

theorem s_W5_rim_p_1196 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1197 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1196

theorem s_W5_rim_p_1198 : FcLB (evalCNF [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_833

theorem s_W5_rim_p_1199 : FcLB (evalCNF [[1], [2, 7]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1047

theorem s_W5_rim_p_1200 : FcLB (evalCNF [[1, 6], [2, 7]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1199

theorem s_W5_rim_p_1201 : FcLB (evalCNF [[12], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1200

theorem s_W5_rim_p_1202 : FcLB (evalCNF [[1, 6], [2, 7], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1201

theorem s_W5_rim_p_1203 : FcLB (evalCNF [[12], [1, 6], [2, 7], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1045

theorem s_W5_rim_p_1204 : FcLB (evalCNF [[11, 12], [12, 13], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_1205 : FcLB (evalCNF [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1204

theorem s_W5_rim_p_1206 : FcLB (evalCNF [[11, 12], [12, 13], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_303

theorem s_W5_rim_p_1207 : FcLB (evalCNF [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1206

theorem s_W5_rim_p_1208 : FcLB (evalCNF [[1, 6], [2, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1016

theorem s_W5_rim_p_1209 : FcLB (evalCNF [[13], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1208

theorem s_W5_rim_p_1210 : FcLB (evalCNF [[11], [13], [1, 6], [2, 7]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1209

theorem s_W5_rim_p_1211 : FcLB (evalCNF [[12], [1, 6], [2, 7], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1196

theorem s_W5_rim_p_1212 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 9 :=
  have hn : isNormCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 1 false = [[6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 1 true = [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 2 false = [[7], [1, 6], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 2 true = [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 6 false = [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 6 true = [[2, 7], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 7 false = [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [11, 12], [12, 13], [6, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 7 true = [[1, 6], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 11 false = [[12], [1, 6], [2, 7], [6, 7, 13]] := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 11 true = [[1, 6], [2, 7], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 12 false = [[11], [13], [1, 6], [2, 7]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [2, 7]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 12 true = [[1, 6], [2, 7], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 13 false = [[12], [1, 6], [2, 7], [6, 7, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 6], [2, 7], [6, 7, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] 13 true = [[1, 6], [2, 7], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 6, 7, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km4 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km2_d2 hn hn1_1 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1207)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1205)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1205)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1195)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1198)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1202 rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1203) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1202 rfl (le_of_ble rfl) s_W5_rim_p_1203)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1211) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1210 rfl (le_of_ble rfl) s_W5_rim_p_1197) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1197)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1213 : FcLB (evalCNF [[3], [1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1212

theorem s_W5_rim_p_1214 : FcLB (evalCNF [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1194

theorem s_W5_rim_p_1215 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1216 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1215

theorem s_W5_rim_p_1217 : FcLB (evalCNF [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1125

theorem s_W5_rim_p_1218 : FcLB (evalCNF [[3], [2, 7]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1047

theorem s_W5_rim_p_1219 : FcLB (evalCNF [[2, 7], [3, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1218

theorem s_W5_rim_p_1220 : FcLB (evalCNF [[12], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1219

theorem s_W5_rim_p_1221 : FcLB (evalCNF [[2, 7], [3, 9], [12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1220

theorem s_W5_rim_p_1222 : FcLB (evalCNF [[2, 7], [3, 9], [7, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1223 : FcLB (evalCNF [[12], [2, 7], [3, 9], [7, 9, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1222

theorem s_W5_rim_p_1224 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_1225 : FcLB (evalCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1224

theorem s_W5_rim_p_1226 : FcLB (evalCNF [[11, 12], [12, 13], [7, 9, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_398

theorem s_W5_rim_p_1227 : FcLB (evalCNF [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1226

theorem s_W5_rim_p_1228 : FcLB (evalCNF [[13], [2, 7], [3, 9]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1179

theorem s_W5_rim_p_1229 : FcLB (evalCNF [[11], [13], [2, 7], [3, 9]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1228

theorem s_W5_rim_p_1230 : FcLB (evalCNF [[12], [2, 7], [3, 9], [7, 9, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1215

theorem s_W5_rim_p_1231 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 9 :=
  have hn : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 2 false = [[7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 2 true = [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 3 false = [[9], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 3 true = [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 7], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 false = [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [3, 9], [11, 12], [12, 13], [9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 7 true = [[3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 false = [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [2, 7], [11, 12], [12, 13], [7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 9 true = [[2, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 false = [[12], [2, 7], [3, 9], [7, 9, 13]] := rfl
  have hr1_11 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 11 true = [[2, 7], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 7], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 false = [[11], [13], [2, 7], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [2, 7], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 12 true = [[2, 7], [3, 9], [7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7], [3, 9], [7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 false = [[12], [2, 7], [3, 9], [7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [2, 7], [3, 9], [7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] 13 true = [[2, 7], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[2, 7], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [2, 3, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1230) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1225)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km4 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km2_d2 hn hn1_3 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1230) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1227)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1230) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1217)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1230) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1214)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1221 rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1223) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1230) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1221 rfl (le_of_ble rfl) s_W5_rim_p_1223)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1230) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1229 rfl (le_of_ble rfl) s_W5_rim_p_1216) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1216)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1232 : FcLB (evalCNF [[1], [2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1231

theorem s_W5_rim_p_1233 : FcLB (evalCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1174

theorem s_W5_rim_p_1234 : FcLB (evalCNF [[2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1231

theorem s_W5_rim_p_1235 : FcLB (evalCNF [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1212

theorem s_W5_rim_p_1236 : FcLB (evalCNF [[1, 6], [2, 7], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1237 : FcLB (evalCNF [[1, 6], [3, 9], [6, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_1238 : FcLB (evalCNF [[9], [1, 6], [2, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1208

theorem s_W5_rim_p_1239 : FcLB (evalCNF [[6], [3, 9]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1130

theorem s_W5_rim_p_1240 : FcLB (evalCNF [[1, 6], [3, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1239

theorem s_W5_rim_p_1241 : FcLB (evalCNF [[7], [1, 6], [3, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1240

theorem s_W5_rim_p_1242 : FcLB (evalCNF [[7], [9], [1, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_322

theorem s_W5_rim_p_1243 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_1236 s_W5_rim_p_1237 s_W5_rim_p_1238 s_W5_rim_p_1241 s_W5_rim_p_1242

theorem s_W5_rim_p_1244 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1243

theorem s_W5_rim_p_1245 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 11]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1244

theorem s_W5_rim_p_1246 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1243

theorem s_W5_rim_p_1247 : FcLB (evalCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1246

set_option maxHeartbeats 4000000 in
theorem s_W5_rim_p_1248 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]]) 12 :=
  have hn : isNormCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 1 false = [[6], [2, 7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_1 : isNormCNF [[6], [2, 7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 1 true = [[2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 2 false = [[7], [1, 6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn0_2 : isNormCNF [[7], [1, 6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr1_2 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 2 true = [[1, 6], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 3 false = [[9], [1, 6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn0_3 : isNormCNF [[9], [1, 6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 3 true = [[1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 9, 11, 13]] := rfl
  have hr0_6 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 6 false = [[1], [2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[1], [2, 7], [3, 9], [11, 12], [12, 13], [7, 9, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 6 true = [[2, 7], [3, 9], [11, 12], [12, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 7], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_7 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 7 false = [[2], [1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[2], [1, 6], [3, 9], [11, 12], [12, 13], [6, 9, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 7 true = [[1, 6], [3, 9], [11, 12], [12, 13]] := rfl
  have hn1_7 : isNormCNF [[1, 6], [3, 9], [11, 12], [12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 9 false = [[3], [1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] := rfl
  have hn0_9 : isNormCNF [[3], [1, 6], [2, 7], [11, 12], [12, 13], [6, 7, 11, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 9 true = [[1, 6], [2, 7], [11, 12], [12, 13]] := rfl
  have hn1_9 : isNormCNF [[1, 6], [2, 7], [11, 12], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 11 false = [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 13]] := rfl
  have hn0_11 : isNormCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 11 true = [[1, 6], [2, 7], [3, 9], [12, 13]] := rfl
  have hn1_11 : isNormCNF [[1, 6], [2, 7], [3, 9], [12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 12 false = [[11], [13], [1, 6], [2, 7], [3, 9]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [1, 6], [2, 7], [3, 9]] = true := rfl
  have hr1_12 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 12 true = [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 6], [2, 7], [3, 9], [6, 7, 9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 13 false = [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [1, 6], [2, 7], [3, 9], [6, 7, 9, 11]] = true := rfl
  have hr1_13 : restrictCNF [[1, 6], [2, 7], [3, 9], [11, 12], [12, 13], [6, 7, 9, 11, 13]] 13 true = [[1, 6], [2, 7], [3, 9], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 6], [2, 7], [3, 9], [11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 6, 7, 9, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km4 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km3 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km3 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km2_d2 hn hn0_1 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1234)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km4 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_W5_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km2_d2 hn hn0_2 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km2_d2 hn hn1_2 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km3 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1233)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km3 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km4 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km2_d2 hn hn0_3 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1235)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1232)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km3 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1175)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km3 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1213)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := true) hn hn0_11 hr1_11 hr0_12 hr0_11 rfl (Or.inr ⟨rfl, hn0_12, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1246) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1247) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_11 hr1_11 hr1_13 hr0_11 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn1_11, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1185)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1245) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_12 hr0_12 hr1_13 hr1_12 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn0_12, rfl⟩) rfl (le_of_ble rfl) s_W5_rim_p_1244) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1193)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_1249 : FcLB (evalCNF [[1, 6], [2, 7], [3, 9], [11, 12], [5, 12, 13], [6, 7, 9, 11, 13]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1248

end FcKernel.Certs
