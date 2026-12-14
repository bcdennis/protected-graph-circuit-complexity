import FcKernel.CertHelpers
import FcKernel.Certs.Q3_adj_p_c0
import FcKernel.Certs.Q3_adj_p_c1
import FcKernel.Certs.Q3_adj_p_c2
import FcKernel.Certs.Q3_adj_p_c3

namespace FcKernel.Certs
set_option maxHeartbeats 4000000

theorem s_Q3_adj_p_1000 : FcLB (evalCNF [[2, 11], [7, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_999

theorem s_Q3_adj_p_1001 : FcLB (evalCNF [[9], [2, 11], [7, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1000

theorem s_Q3_adj_p_1002 : FcLB (evalCNF [[1], [7, 13]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_998

theorem s_Q3_adj_p_1003 : FcLB (evalCNF [[1, 9], [7, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1002

theorem s_Q3_adj_p_1004 : FcLB (evalCNF [[11], [1, 9], [7, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1003

theorem s_Q3_adj_p_1005 : FcLB (evalCNF [[11], [7, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_998

theorem s_Q3_adj_p_1006 : FcLB (evalCNF [[9], [11], [7, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1005

theorem s_Q3_adj_p_1007 : FcLB (evalCNF [[1, 9], [2, 11], [7, 13], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_995 s_Q3_adj_p_996 s_Q3_adj_p_1001 s_Q3_adj_p_1004 s_Q3_adj_p_1006

theorem s_Q3_adj_p_1008 : FcLB (evalCNF [[1, 9], [2, 11], [7, 13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1007

theorem s_Q3_adj_p_1009 : FcLB (evalCNF [[1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1008

theorem s_Q3_adj_p_1010 : FcLB (evalCNF [[15], [1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1009

theorem s_Q3_adj_p_1011 : FcLB (evalCNF [[1, 9], [11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_363

theorem s_Q3_adj_p_1012 : FcLB (evalCNF [[1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1011

theorem s_Q3_adj_p_1013 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1014 : FcLB (evalCNF [[11, 12], [12, 17], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1013

theorem s_Q3_adj_p_1015 : FcLB (evalCNF [[11, 12], [12, 17], [7, 13, 17], [9, 11, 13]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_110 s_Q3_adj_p_1014

theorem s_Q3_adj_p_1016 : FcLB (evalCNF [[12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1015

theorem s_Q3_adj_p_1017 : FcLB (evalCNF [[1, 9], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1016

theorem s_Q3_adj_p_1018 : FcLB (evalCNF [[4], [1, 9], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1017

theorem s_Q3_adj_p_1019 : FcLB (evalCNF [[4, 15], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_837

theorem s_Q3_adj_p_1020 : FcLB (evalCNF [[1, 9], [4, 15], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1019

theorem s_Q3_adj_p_1021 : FcLB (evalCNF [[4, 15], [11, 12], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1022 : FcLB (evalCNF [[9], [4, 15], [11, 12], [12, 15]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1021

theorem s_Q3_adj_p_1023 : FcLB (evalCNF [[4, 15], [9, 11], [11, 12], [12, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1024 : FcLB (evalCNF [[1, 9], [4, 15], [9, 11], [11, 12], [12, 15]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1022 s_Q3_adj_p_1023

theorem s_Q3_adj_p_1025 : FcLB (evalCNF [[1, 9], [4, 15], [9, 11], [11, 12], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1024

theorem s_Q3_adj_p_1026 : FcLB (evalCNF [[1, 9], [4, 15], [11, 12], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1025

theorem s_Q3_adj_p_1027 : FcLB (evalCNF [[1, 9], [4, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1026

theorem s_Q3_adj_p_1028 : FcLB (evalCNF [[9], [4, 15], [7, 17], [11, 12], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_760

theorem s_Q3_adj_p_1029 : FcLB (evalCNF [[4, 15], [7, 17], [9, 11], [11, 12], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_760

theorem s_Q3_adj_p_1030 : FcLB (evalCNF [[1, 9], [4, 15], [7, 17], [9, 11], [11, 12], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1028 s_Q3_adj_p_1029

theorem s_Q3_adj_p_1031 : FcLB (evalCNF [[1, 9], [4, 15], [7, 17], [9, 11], [2, 11, 12], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1030

theorem s_Q3_adj_p_1032 : FcLB (evalCNF [[7, 13], [11, 12], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1033 : FcLB (evalCNF [[1, 9], [11, 12], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1034 : FcLB (evalCNF [[7, 13], [11, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1005

theorem s_Q3_adj_p_1035 : FcLB (evalCNF [[9], [7, 13], [11, 12]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1034

theorem s_Q3_adj_p_1036 : FcLB (evalCNF [[1], [11, 12]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_757

theorem s_Q3_adj_p_1037 : FcLB (evalCNF [[1, 9], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1036

theorem s_Q3_adj_p_1038 : FcLB (evalCNF [[13], [1, 9], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1037

theorem s_Q3_adj_p_1039 : FcLB (evalCNF [[13], [11, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_757

theorem s_Q3_adj_p_1040 : FcLB (evalCNF [[9], [13], [11, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1039

theorem s_Q3_adj_p_1041 : FcLB (evalCNF [[1, 9], [7, 13], [11, 12], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_1032 s_Q3_adj_p_1033 s_Q3_adj_p_1035 s_Q3_adj_p_1038 s_Q3_adj_p_1040

theorem s_Q3_adj_p_1042 : FcLB (evalCNF [[15], [1, 9], [7, 13], [11, 12], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1041

theorem s_Q3_adj_p_1043 : FcLB (evalCNF [[1, 9], [7, 13], [11, 12], [12, 15], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1041

theorem s_Q3_adj_p_1044 : FcLB (evalCNF [[1, 9], [4, 15], [7, 13], [11, 12], [12, 15], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1042 s_Q3_adj_p_1043

theorem s_Q3_adj_p_1045 : FcLB (evalCNF [[1, 9], [4, 15], [7, 13], [12, 15], [2, 11, 12], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1044

theorem s_Q3_adj_p_1046 : FcLB (evalCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 13 :=
  have hn : isNormCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 1 false = [[9], [4, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] := rfl
  have hn0_1 : isNormCNF [[9], [4, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 1 true = [[4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hr0_2 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 2 false = [[1, 9], [4, 15], [11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_2 : isNormCNF [[1, 9], [4, 15], [11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 2 true = [[1, 9], [4, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [4, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 4 false = [[15], [1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13]] := rfl
  have hn0_4 : isNormCNF [[15], [1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 4 true = [[1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 7 false = [[1, 9], [4, 15], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_7 : isNormCNF [[1, 9], [4, 15], [13, 17], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 7 true = [[1, 9], [4, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [4, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 9 false = [[1], [4, 15], [11, 13], [2, 11, 12], [7, 13, 17], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 15], [11, 13], [2, 11, 12], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 9 true = [[4, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 11 false = [[1, 9], [2, 12], [4, 15], [9, 13], [7, 13, 17], [12, 15, 17]] := rfl
  have hn0_11 : isNormCNF [[1, 9], [2, 12], [4, 15], [9, 13], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 11 true = [[1, 9], [4, 15], [7, 13, 17], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 9], [4, 15], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 12 false = [[1, 9], [2, 11], [4, 15], [15, 17], [7, 13, 17], [9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [2, 11], [4, 15], [15, 17], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 12 true = [[1, 9], [4, 15], [7, 13, 17], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [4, 15], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 13 false = [[1, 9], [4, 15], [7, 17], [9, 11], [2, 11, 12], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [4, 15], [7, 17], [9, 11], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 13 true = [[1, 9], [4, 15], [2, 11, 12], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [4, 15], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 15 false = [[4], [1, 9], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]] := rfl
  have hn0_15 : isNormCNF [[4], [1, 9], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr1_15 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 15 true = [[1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13]] := rfl
  have hn1_15 : isNormCNF [[1, 9], [2, 11, 12], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 17 false = [[1, 9], [4, 15], [7, 13], [12, 15], [2, 11, 12], [9, 11, 13]] := rfl
  have hn0_17 : isNormCNF [[1, 9], [4, 15], [7, 13], [12, 15], [2, 11, 12], [9, 11, 13]] = true := rfl
  have hr1_17 : restrictCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 17 true = [[1, 9], [4, 15], [2, 11, 12], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[1, 9], [4, 15], [2, 11, 12], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 7, 9, 11, 12, 13, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km6 hn hn0_1 hr0_1 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_973 rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_974) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_976)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_983) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_990)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km6 hn hn0_4 hr0_4 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1009 rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_Q3_adj_p_1012)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1010) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1012)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1020) (fg_km1_d2 hn hn0_17 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1027) (fg_km4 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km5 hn hn1_15 hr1_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_973 rfl (le_of_ble rfl) s_Q3_adj_p_982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_982) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_992)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_994)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1031)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1018) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1045)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_1047 : FcLB (evalCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [6, 12, 15, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1046

theorem s_Q3_adj_p_1048 : FcLB (evalCNF [[1, 9], [4, 15], [2, 11, 12], [7, 13, 17], [3, 9, 11, 13], [6, 12, 15, 17]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1047

theorem s_Q3_adj_p_1049 : FcLB (evalCNF [[1, 9], [4, 15], [2, 11, 12], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1048

theorem s_Q3_adj_p_1050 : FcLB (evalCNF [[1, 9], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1049

theorem s_Q3_adj_p_1051 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1050

theorem s_Q3_adj_p_1052 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_162

theorem s_Q3_adj_p_1053 : FcLB (evalCNF [[9, 10], [10, 14], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1052

theorem s_Q3_adj_p_1054 : FcLB (evalCNF [[9, 10], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_44

theorem s_Q3_adj_p_1055 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1054

theorem s_Q3_adj_p_1056 : FcLB (evalCNF [[9, 10], [9, 13], [13, 17], [14, 15], [15, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_395 s_Q3_adj_p_396

theorem s_Q3_adj_p_1057 : FcLB (evalCNF [[9, 10], [9, 13], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1056

theorem s_Q3_adj_p_1058 : FcLB (evalCNF [[9, 10], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1057

theorem s_Q3_adj_p_1059 : FcLB (evalCNF [[9, 10], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1058

theorem s_Q3_adj_p_1060 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [13, 17], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_401 s_Q3_adj_p_402

theorem s_Q3_adj_p_1061 : FcLB (evalCNF [[2, 12], [9, 10], [9, 13], [14, 15], [7, 13, 17], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1060

theorem s_Q3_adj_p_1062 : FcLB (evalCNF [[2, 11], [9, 10], [13, 17], [14, 15], [15, 17], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_869 s_Q3_adj_p_870

theorem s_Q3_adj_p_1063 : FcLB (evalCNF [[2, 11], [9, 10], [14, 15], [15, 17], [7, 13, 17], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1062

theorem s_Q3_adj_p_1064 : FcLB (evalCNF [[9, 10], [13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1054

theorem s_Q3_adj_p_1065 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_104

theorem s_Q3_adj_p_1066 : FcLB (evalCNF [[9, 10], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1065

theorem s_Q3_adj_p_1067 : FcLB (evalCNF [[9], [7, 17], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_736

theorem s_Q3_adj_p_1068 : FcLB (evalCNF [[7, 17], [9, 11], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_736

theorem s_Q3_adj_p_1069 : FcLB (evalCNF [[7, 17], [9, 10], [9, 11], [11, 12], [14, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1067 s_Q3_adj_p_1068

theorem s_Q3_adj_p_1070 : FcLB (evalCNF [[7, 17], [9, 10], [9, 11], [14, 15], [2, 11, 12], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1069

theorem s_Q3_adj_p_1071 : FcLB (evalCNF [[9, 10], [11, 12], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1072 : FcLB (evalCNF [[9], [11, 12]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_757

theorem s_Q3_adj_p_1073 : FcLB (evalCNF [[9, 10], [11, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1072

theorem s_Q3_adj_p_1074 : FcLB (evalCNF [[13], [9, 10], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1073

theorem s_Q3_adj_p_1075 : FcLB (evalCNF [[7, 13], [9, 10], [11, 12], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_1071 s_Q3_adj_p_1032 s_Q3_adj_p_1074 s_Q3_adj_p_1035 s_Q3_adj_p_1040

theorem s_Q3_adj_p_1076 : FcLB (evalCNF [[15], [7, 13], [9, 10], [11, 12], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1075

theorem s_Q3_adj_p_1077 : FcLB (evalCNF [[7, 13], [9, 10], [11, 12], [12, 15], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1075

theorem s_Q3_adj_p_1078 : FcLB (evalCNF [[7, 13], [9, 10], [11, 12], [12, 15], [14, 15], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1076 s_Q3_adj_p_1077

theorem s_Q3_adj_p_1079 : FcLB (evalCNF [[7, 13], [9, 10], [12, 15], [14, 15], [2, 11, 12], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1078

theorem s_Q3_adj_p_1080 : FcLB (evalCNF [[11, 12], [11, 13], [14, 15], [7, 13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_28

theorem s_Q3_adj_p_1081 : FcLB (evalCNF [[11, 13], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1080

theorem s_Q3_adj_p_1082 : FcLB (evalCNF [[10], [11, 13], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1081

theorem s_Q3_adj_p_1083 : FcLB (evalCNF [[2, 12], [14, 15], [7, 13, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_702

theorem s_Q3_adj_p_1084 : FcLB (evalCNF [[14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1083

theorem s_Q3_adj_p_1085 : FcLB (evalCNF [[11, 12], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_44

theorem s_Q3_adj_p_1086 : FcLB (evalCNF [[14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1085

theorem s_Q3_adj_p_1087 : FcLB (evalCNF [[7, 13], [9, 10], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1088 : FcLB (evalCNF [[2, 11], [9, 10], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1089 : FcLB (evalCNF [[9], [7, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_998

theorem s_Q3_adj_p_1090 : FcLB (evalCNF [[7, 13], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1089

theorem s_Q3_adj_p_1091 : FcLB (evalCNF [[11], [7, 13], [9, 10]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1090

theorem s_Q3_adj_p_1092 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_Q3_adj_p_1093 : FcLB (evalCNF [[2, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1092

theorem s_Q3_adj_p_1094 : FcLB (evalCNF [[9], [2, 11]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1093

theorem s_Q3_adj_p_1095 : FcLB (evalCNF [[2, 11], [9, 10]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1094

theorem s_Q3_adj_p_1096 : FcLB (evalCNF [[13], [2, 11], [9, 10]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1095

theorem s_Q3_adj_p_1097 : FcLB (evalCNF [[13], [9, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_780

theorem s_Q3_adj_p_1098 : FcLB (evalCNF [[11], [13], [9, 10]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1097

theorem s_Q3_adj_p_1099 : FcLB (evalCNF [[2, 11], [7, 13], [9, 10], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_1087 s_Q3_adj_p_1088 s_Q3_adj_p_1091 s_Q3_adj_p_1096 s_Q3_adj_p_1098

theorem s_Q3_adj_p_1100 : FcLB (evalCNF [[2, 11], [9, 10], [7, 13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1099

theorem s_Q3_adj_p_1101 : FcLB (evalCNF [[9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1100

theorem s_Q3_adj_p_1102 : FcLB (evalCNF [[15], [9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1101

theorem s_Q3_adj_p_1103 : FcLB (evalCNF [[9, 10], [11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_122

theorem s_Q3_adj_p_1104 : FcLB (evalCNF [[9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1103

theorem s_Q3_adj_p_1105 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [7, 13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_111

theorem s_Q3_adj_p_1106 : FcLB (evalCNF [[9, 10], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1105

theorem s_Q3_adj_p_1107 : FcLB (evalCNF [[14], [9, 10], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1106

theorem s_Q3_adj_p_1108 : FcLB (evalCNF [[9], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1084

theorem s_Q3_adj_p_1109 : FcLB (evalCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 13 :=
  have hn : isNormCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_2 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 2 false = [[9, 10], [11, 12], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hr1_2 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 2 true = [[9, 10], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_2 : isNormCNF [[9, 10], [14, 15], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_7 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 7 false = [[9, 10], [13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_7 : isNormCNF [[9, 10], [13, 17], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_7 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 7 true = [[9, 10], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_7 : isNormCNF [[9, 10], [14, 15], [2, 11, 12], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 9 false = [[10], [11, 13], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 13], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 9 true = [[14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 10 false = [[9], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [14, 15], [2, 11, 12], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 10 true = [[14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 11 false = [[2, 12], [9, 10], [9, 13], [14, 15], [7, 13, 17], [12, 15, 17]] := rfl
  have hn0_11 : isNormCNF [[2, 12], [9, 10], [9, 13], [14, 15], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 11 true = [[9, 10], [14, 15], [7, 13, 17], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [14, 15], [7, 13, 17], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 12 false = [[2, 11], [9, 10], [14, 15], [15, 17], [7, 13, 17], [9, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 11], [9, 10], [14, 15], [15, 17], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 12 true = [[9, 10], [14, 15], [7, 13, 17], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [14, 15], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 13 false = [[7, 17], [9, 10], [9, 11], [14, 15], [2, 11, 12], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[7, 17], [9, 10], [9, 11], [14, 15], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 13 true = [[9, 10], [14, 15], [2, 11, 12], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [14, 15], [2, 11, 12], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 14 false = [[15], [9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 14 true = [[9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 15 false = [[14], [9, 10], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [9, 10], [12, 17], [2, 11, 12], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 15 true = [[9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [2, 11, 12], [7, 13, 17], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 17 false = [[7, 13], [9, 10], [12, 15], [14, 15], [2, 11, 12], [9, 11, 13]] := rfl
  have hn0_17 : isNormCNF [[7, 13], [9, 10], [12, 15], [14, 15], [2, 11, 12], [9, 11, 13]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [14, 15], [2, 11, 12], [7, 13, 17], [9, 11, 13], [12, 15, 17]] 17 true = [[9, 10], [14, 15], [2, 11, 12], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [14, 15], [2, 11, 12], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [2, 7, 9, 10, 11, 12, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1055) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1059)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1064) (fg_km1_d2 hn hn0_17 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1066) (fg_km4 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km5 hn hn0_10 hr1_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1084 rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d1 hn hr1_10 rfl (le_of_ble rfl) s_Q3_adj_p_1086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km4 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km5 hn hn1_15 hr1_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1084 rfl (le_of_ble rfl) s_Q3_adj_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1082) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1108) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1086)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1061)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1063)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1070)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km6 hn hn0_14 hr0_14 hr1_15 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1101 rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Q3_adj_p_1104)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1102) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1104)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1107) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079) (fg_km4 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1079)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_1110 : FcLB (evalCNF [[9, 10], [14, 15], [2, 11, 12], [5, 10, 14], [7, 13, 17], [9, 11, 13], [12, 15, 17]]) 15 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1053 s_Q3_adj_p_1109

theorem s_Q3_adj_p_1111 : FcLB (evalCNF [[9, 10], [14, 15], [2, 11, 12], [5, 10, 14], [7, 13, 17], [9, 11, 13], [6, 12, 15, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1110

theorem s_Q3_adj_p_1112 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14], [7, 13, 17], [9, 11, 13], [6, 12, 15, 17]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1111

theorem s_Q3_adj_p_1113 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14], [7, 13, 17], [3, 9, 11, 13], [6, 12, 15, 17]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1112

theorem s_Q3_adj_p_1114 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14], [7, 13, 17], [3, 9, 11, 13], [6, 12, 15, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1113

theorem s_Q3_adj_p_1115 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [5, 10, 14, 16], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_200

theorem s_Q3_adj_p_1116 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [9, 11, 13], [12, 15, 17], [5, 10, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1115

theorem s_Q3_adj_p_1117 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [12, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1116

theorem s_Q3_adj_p_1118 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [12, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1117

theorem s_Q3_adj_p_1119 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [12, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1118

theorem s_Q3_adj_p_1120 : FcLB (evalCNF [[4, 14], [9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_915

theorem s_Q3_adj_p_1121 : FcLB (evalCNF [[2, 11], [4, 14], [9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1120

theorem s_Q3_adj_p_1122 : FcLB (evalCNF [[4, 14], [13, 16], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1123 : FcLB (evalCNF [[11], [4, 14], [13, 16], [14, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1122

theorem s_Q3_adj_p_1124 : FcLB (evalCNF [[4, 14], [11, 13], [13, 16], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1125 : FcLB (evalCNF [[2, 11], [4, 14], [11, 13], [13, 16], [14, 16]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1123 s_Q3_adj_p_1124

theorem s_Q3_adj_p_1126 : FcLB (evalCNF [[2, 11], [4, 14], [11, 13], [13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1125

theorem s_Q3_adj_p_1127 : FcLB (evalCNF [[2, 11], [4, 14], [13, 16], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1126

theorem s_Q3_adj_p_1128 : FcLB (evalCNF [[2, 11], [4, 14], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1127

theorem s_Q3_adj_p_1129 : FcLB (evalCNF [[1, 10], [2, 11], [4, 14], [11, 13], [13, 16], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_934 s_Q3_adj_p_935

theorem s_Q3_adj_p_1130 : FcLB (evalCNF [[1, 10], [2, 11], [4, 14], [11, 13], [7, 13, 16], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1129

theorem s_Q3_adj_p_1131 : FcLB (evalCNF [[1, 9], [2, 11], [4, 14], [13, 16], [14, 16], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_596 s_Q3_adj_p_597

theorem s_Q3_adj_p_1132 : FcLB (evalCNF [[1, 9], [2, 11], [4, 14], [14, 16], [7, 13, 16], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1131

theorem s_Q3_adj_p_1133 : FcLB (evalCNF [[1, 10], [4, 14], [7, 13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_665

theorem s_Q3_adj_p_1134 : FcLB (evalCNF [[4, 14], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1133

theorem s_Q3_adj_p_1135 : FcLB (evalCNF [[11], [4, 14], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1134

theorem s_Q3_adj_p_1136 : FcLB (evalCNF [[4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1120

theorem s_Q3_adj_p_1137 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1138 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14, 16]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1137

theorem s_Q3_adj_p_1139 : FcLB (evalCNF [[9, 10], [9, 13], [7, 13, 16], [10, 14, 16]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_62 s_Q3_adj_p_1138

theorem s_Q3_adj_p_1140 : FcLB (evalCNF [[4, 14], [9, 10], [9, 13], [7, 13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1139

theorem s_Q3_adj_p_1141 : FcLB (evalCNF [[4, 14], [9, 13], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1140

theorem s_Q3_adj_p_1142 : FcLB (evalCNF [[2], [4, 14], [9, 13], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1141

theorem s_Q3_adj_p_1143 : FcLB (evalCNF [[1, 9], [2, 11], [7, 13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1007

theorem s_Q3_adj_p_1144 : FcLB (evalCNF [[2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1143

theorem s_Q3_adj_p_1145 : FcLB (evalCNF [[14], [2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1144

theorem s_Q3_adj_p_1146 : FcLB (evalCNF [[2, 11], [9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_576

theorem s_Q3_adj_p_1147 : FcLB (evalCNF [[2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1146

theorem s_Q3_adj_p_1148 : FcLB (evalCNF [[9, 10], [9, 11], [10, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1149 : FcLB (evalCNF [[9, 10], [10, 16], [9, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1148

theorem s_Q3_adj_p_1150 : FcLB (evalCNF [[9, 10], [10, 16], [7, 13, 16], [9, 11, 13]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_126 s_Q3_adj_p_1149

theorem s_Q3_adj_p_1151 : FcLB (evalCNF [[2, 11], [9, 10], [10, 16], [7, 13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1150

theorem s_Q3_adj_p_1152 : FcLB (evalCNF [[2, 11], [10, 16], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1151

theorem s_Q3_adj_p_1153 : FcLB (evalCNF [[4], [2, 11], [10, 16], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1152

theorem s_Q3_adj_p_1154 : FcLB (evalCNF [[2, 11], [4, 14], [9, 10], [13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_915

theorem s_Q3_adj_p_1155 : FcLB (evalCNF [[2, 11], [4, 14], [13, 16], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1154

theorem s_Q3_adj_p_1156 : FcLB (evalCNF [[4, 14], [9, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1157 : FcLB (evalCNF [[11], [4, 14], [9, 10], [10, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1156

theorem s_Q3_adj_p_1158 : FcLB (evalCNF [[4, 14], [9, 10], [9, 11], [10, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1159 : FcLB (evalCNF [[2, 11], [4, 14], [9, 10], [9, 11], [10, 14]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1157 s_Q3_adj_p_1158

theorem s_Q3_adj_p_1160 : FcLB (evalCNF [[2, 11], [4, 14], [9, 10], [9, 11], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1159

theorem s_Q3_adj_p_1161 : FcLB (evalCNF [[2, 11], [4, 14], [9, 10], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1160

theorem s_Q3_adj_p_1162 : FcLB (evalCNF [[2, 11], [4, 14], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1161

theorem s_Q3_adj_p_1163 : FcLB (evalCNF [[11], [4, 14], [7, 16], [9, 10], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_783

theorem s_Q3_adj_p_1164 : FcLB (evalCNF [[4, 14], [7, 16], [9, 10], [9, 11], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_783

theorem s_Q3_adj_p_1165 : FcLB (evalCNF [[2, 11], [4, 14], [7, 16], [9, 10], [9, 11], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1163 s_Q3_adj_p_1164

theorem s_Q3_adj_p_1166 : FcLB (evalCNF [[2, 11], [4, 14], [7, 16], [9, 11], [1, 9, 10], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1165

theorem s_Q3_adj_p_1167 : FcLB (evalCNF [[14], [2, 11], [7, 13], [9, 10], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1099

theorem s_Q3_adj_p_1168 : FcLB (evalCNF [[2, 11], [7, 13], [9, 10], [10, 14], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1099

theorem s_Q3_adj_p_1169 : FcLB (evalCNF [[2, 11], [4, 14], [7, 13], [9, 10], [10, 14], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1167 s_Q3_adj_p_1168

theorem s_Q3_adj_p_1170 : FcLB (evalCNF [[2, 11], [4, 14], [7, 13], [10, 14], [1, 9, 10], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1169

theorem s_Q3_adj_p_1171 : FcLB (evalCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 13 :=
  have hn : isNormCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_1 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 1 false = [[2, 11], [4, 14], [9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hr1_1 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 1 true = [[2, 11], [4, 14], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [4, 14], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_2 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 2 false = [[11], [4, 14], [1, 9, 10], [7, 13, 16], [10, 14, 16]] := rfl
  have hn0_2 : isNormCNF [[11], [4, 14], [1, 9, 10], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr1_2 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 2 true = [[4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_2 : isNormCNF [[4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_4 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 4 false = [[14], [2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13]] := rfl
  have hn0_4 : isNormCNF [[14], [2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr1_4 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 4 true = [[2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_4 : isNormCNF [[2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_7 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 7 false = [[2, 11], [4, 14], [13, 16], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_7 : isNormCNF [[2, 11], [4, 14], [13, 16], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_7 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 7 true = [[2, 11], [4, 14], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_7 : isNormCNF [[2, 11], [4, 14], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_9 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 9 false = [[1, 10], [2, 11], [4, 14], [11, 13], [7, 13, 16], [10, 14, 16]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [2, 11], [4, 14], [11, 13], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr1_9 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 9 true = [[2, 11], [4, 14], [7, 13, 16], [10, 14, 16]] := rfl
  have hn1_9 : isNormCNF [[2, 11], [4, 14], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr0_10 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 10 false = [[1, 9], [2, 11], [4, 14], [14, 16], [7, 13, 16], [9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [2, 11], [4, 14], [14, 16], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 10 true = [[2, 11], [4, 14], [7, 13, 16], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 11], [4, 14], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 11 false = [[2], [4, 14], [9, 13], [1, 9, 10], [7, 13, 16], [10, 14, 16]] := rfl
  have hn0_11 : isNormCNF [[2], [4, 14], [9, 13], [1, 9, 10], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 11 true = [[4, 14], [1, 9, 10], [7, 13, 16], [10, 14, 16]] := rfl
  have hn1_11 : isNormCNF [[4, 14], [1, 9, 10], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 13 false = [[2, 11], [4, 14], [7, 16], [9, 11], [1, 9, 10], [10, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[2, 11], [4, 14], [7, 16], [9, 11], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 13 true = [[2, 11], [4, 14], [1, 9, 10], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[2, 11], [4, 14], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 14 false = [[4], [2, 11], [10, 16], [1, 9, 10], [7, 13, 16], [9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[4], [2, 11], [10, 16], [1, 9, 10], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 14 true = [[2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[2, 11], [1, 9, 10], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr0_16 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 16 false = [[2, 11], [4, 14], [7, 13], [10, 14], [1, 9, 10], [9, 11, 13]] := rfl
  have hn0_16 : isNormCNF [[2, 11], [4, 14], [7, 13], [10, 14], [1, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_16 : restrictCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 16 true = [[2, 11], [4, 14], [1, 9, 10], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[2, 11], [4, 14], [1, 9, 10], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 4, 7, 9, 10, 11, 13, 14, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1121) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1128)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km6 hn hn0_2 hr0_2 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1134 rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1135) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1136)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km6 hn hn0_4 hr0_4 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1144 rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_Q3_adj_p_1147)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1145) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1147)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1155) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1162) (fg_km4 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1130)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1132)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1134 rfl (le_of_ble rfl) s_Q3_adj_p_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1142) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1166)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1153) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1170)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_1172 : FcLB (evalCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [9, 11, 13], [5, 10, 14, 16]]) 14 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1171

theorem s_Q3_adj_p_1173 : FcLB (evalCNF [[2, 11], [4, 14], [1, 9, 10], [7, 13, 16], [3, 9, 11, 13], [5, 10, 14, 16]]) 15 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1172

theorem s_Q3_adj_p_1174 : FcLB (evalCNF [[2, 11], [4, 14], [1, 9, 10], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1173

theorem s_Q3_adj_p_1175 : FcLB (evalCNF [[2, 11], [1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1174

theorem s_Q3_adj_p_1176 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1175

theorem s_Q3_adj_p_1177 : FcLB (evalCNF [[9, 10], [11, 12], [12, 15], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_180

theorem s_Q3_adj_p_1178 : FcLB (evalCNF [[11, 12], [12, 15], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1177

theorem s_Q3_adj_p_1179 : FcLB (evalCNF [[9, 10], [11, 12], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_77

theorem s_Q3_adj_p_1180 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1179

theorem s_Q3_adj_p_1181 : FcLB (evalCNF [[11, 12], [11, 13], [13, 16], [14, 15], [14, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_587 s_Q3_adj_p_209

theorem s_Q3_adj_p_1182 : FcLB (evalCNF [[11, 12], [11, 13], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1181

theorem s_Q3_adj_p_1183 : FcLB (evalCNF [[11, 12], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1182

theorem s_Q3_adj_p_1184 : FcLB (evalCNF [[11, 12], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1183

theorem s_Q3_adj_p_1185 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [13, 16], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_592 s_Q3_adj_p_593

theorem s_Q3_adj_p_1186 : FcLB (evalCNF [[1, 10], [11, 12], [11, 13], [14, 15], [7, 13, 16], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1185

theorem s_Q3_adj_p_1187 : FcLB (evalCNF [[1, 9], [11, 12], [13, 16], [14, 15], [14, 16], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_938 s_Q3_adj_p_939

theorem s_Q3_adj_p_1188 : FcLB (evalCNF [[1, 9], [11, 12], [14, 15], [14, 16], [7, 13, 16], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1187

theorem s_Q3_adj_p_1189 : FcLB (evalCNF [[11, 12], [13, 16], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1179

theorem s_Q3_adj_p_1190 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_106

theorem s_Q3_adj_p_1191 : FcLB (evalCNF [[11, 12], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1190

theorem s_Q3_adj_p_1192 : FcLB (evalCNF [[11], [7, 16], [9, 10], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_741

theorem s_Q3_adj_p_1193 : FcLB (evalCNF [[7, 16], [9, 10], [9, 11], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_741

theorem s_Q3_adj_p_1194 : FcLB (evalCNF [[7, 16], [9, 10], [9, 11], [11, 12], [14, 15], [10, 14, 16]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1192 s_Q3_adj_p_1193

theorem s_Q3_adj_p_1195 : FcLB (evalCNF [[7, 16], [9, 11], [11, 12], [14, 15], [1, 9, 10], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1194

theorem s_Q3_adj_p_1196 : FcLB (evalCNF [[14], [7, 13], [9, 10], [11, 12], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1075

theorem s_Q3_adj_p_1197 : FcLB (evalCNF [[7, 13], [9, 10], [10, 14], [11, 12], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1075

theorem s_Q3_adj_p_1198 : FcLB (evalCNF [[7, 13], [9, 10], [10, 14], [11, 12], [14, 15], [9, 11, 13]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1196 s_Q3_adj_p_1197

theorem s_Q3_adj_p_1199 : FcLB (evalCNF [[7, 13], [10, 14], [11, 12], [14, 15], [1, 9, 10], [9, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1198

theorem s_Q3_adj_p_1200 : FcLB (evalCNF [[9, 10], [9, 13], [14, 15], [7, 13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_63

theorem s_Q3_adj_p_1201 : FcLB (evalCNF [[9, 13], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1200

theorem s_Q3_adj_p_1202 : FcLB (evalCNF [[12], [9, 13], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1201

theorem s_Q3_adj_p_1203 : FcLB (evalCNF [[1, 10], [14, 15], [7, 13, 16], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_710

theorem s_Q3_adj_p_1204 : FcLB (evalCNF [[14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1203

theorem s_Q3_adj_p_1205 : FcLB (evalCNF [[11], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1204

theorem s_Q3_adj_p_1206 : FcLB (evalCNF [[9, 10], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_77

theorem s_Q3_adj_p_1207 : FcLB (evalCNF [[14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1206

theorem s_Q3_adj_p_1208 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [7, 13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_127

theorem s_Q3_adj_p_1209 : FcLB (evalCNF [[10, 16], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1208

theorem s_Q3_adj_p_1210 : FcLB (evalCNF [[15], [10, 16], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1209

theorem s_Q3_adj_p_1211 : FcLB (evalCNF [[1, 9], [11, 12], [7, 13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1041

theorem s_Q3_adj_p_1212 : FcLB (evalCNF [[11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1211

theorem s_Q3_adj_p_1213 : FcLB (evalCNF [[14], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1212

theorem s_Q3_adj_p_1214 : FcLB (evalCNF [[9, 10], [11, 12], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_138

theorem s_Q3_adj_p_1215 : FcLB (evalCNF [[11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1214

theorem s_Q3_adj_p_1216 : FcLB (evalCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 13 :=
  have hn : isNormCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_1 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 1 false = [[9, 10], [11, 12], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hr1_1 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 1 true = [[11, 12], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_1 : isNormCNF [[11, 12], [14, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_7 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 7 false = [[11, 12], [13, 16], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_7 : isNormCNF [[11, 12], [13, 16], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_7 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 7 true = [[11, 12], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_7 : isNormCNF [[11, 12], [14, 15], [1, 9, 10], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_9 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 9 false = [[1, 10], [11, 12], [11, 13], [14, 15], [7, 13, 16], [10, 14, 16]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [11, 12], [11, 13], [14, 15], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr1_9 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 9 true = [[11, 12], [14, 15], [7, 13, 16], [10, 14, 16]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [14, 15], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr0_10 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 10 false = [[1, 9], [11, 12], [14, 15], [14, 16], [7, 13, 16], [9, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [11, 12], [14, 15], [14, 16], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 10 true = [[11, 12], [14, 15], [7, 13, 16], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [14, 15], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 11 false = [[12], [9, 13], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [9, 13], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 11 true = [[14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]] := rfl
  have hn1_11 : isNormCNF [[14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 12 false = [[11], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [14, 15], [1, 9, 10], [7, 13, 16], [10, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 12 true = [[14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 13 false = [[7, 16], [9, 11], [11, 12], [14, 15], [1, 9, 10], [10, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[7, 16], [9, 11], [11, 12], [14, 15], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 13 true = [[11, 12], [14, 15], [1, 9, 10], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [14, 15], [1, 9, 10], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 14 false = [[15], [10, 16], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[15], [10, 16], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 14 true = [[11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 15 false = [[14], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 15 true = [[11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 16 false = [[7, 13], [10, 14], [11, 12], [14, 15], [1, 9, 10], [9, 11, 13]] := rfl
  have hn0_16 : isNormCNF [[7, 13], [10, 14], [11, 12], [14, 15], [1, 9, 10], [9, 11, 13]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [14, 15], [1, 9, 10], [7, 13, 16], [9, 11, 13], [10, 14, 16]] 16 true = [[11, 12], [14, 15], [1, 9, 10], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [14, 15], [1, 9, 10], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [1, 7, 9, 10, 11, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1180) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1184)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_15 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km1_d2 hn hn1_15 hr1_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1189) (fg_km1_d2 hn hn0_16 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1191) (fg_km4 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1213) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1186)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1188)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1204 rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km2_d1 hn hr1_12 rfl (le_of_ble rfl) s_Q3_adj_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1204 rfl (le_of_ble rfl) s_Q3_adj_p_1202)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1213) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1202) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199) (fg_km4 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1205) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1207)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1213) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1195)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km5 hn hn0_15 hr1_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1212 rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km2_d1 hn hr1_15 rfl (le_of_ble rfl) s_Q3_adj_p_1215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1210) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1199)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1213) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1213) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1215) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1215)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_1217 : FcLB (evalCNF [[11, 12], [14, 15], [1, 9, 10], [6, 12, 15], [7, 13, 16], [9, 11, 13], [10, 14, 16]]) 15 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_1178 s_Q3_adj_p_1216

theorem s_Q3_adj_p_1218 : FcLB (evalCNF [[11, 12], [14, 15], [1, 9, 10], [6, 12, 15], [7, 13, 16], [9, 11, 13], [5, 10, 14, 16]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1217

theorem s_Q3_adj_p_1219 : FcLB (evalCNF [[11, 12], [1, 9, 10], [4, 14, 15], [6, 12, 15], [7, 13, 16], [9, 11, 13], [5, 10, 14, 16]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1218

theorem s_Q3_adj_p_1220 : FcLB (evalCNF [[11, 12], [1, 9, 10], [4, 14, 15], [6, 12, 15], [7, 13, 16], [3, 9, 11, 13], [5, 10, 14, 16]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1219

theorem s_Q3_adj_p_1221 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [6, 12, 15], [7, 13, 16], [3, 9, 11, 13], [5, 10, 14, 16]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1220

theorem s_Q3_adj_p_1222 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17], [6, 12, 15, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_199

theorem s_Q3_adj_p_1223 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [13, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1222

theorem s_Q3_adj_p_1224 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [9, 11, 13], [13, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]]) 16 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1223

theorem s_Q3_adj_p_1225 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [13, 16, 17], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1224

theorem s_Q3_adj_p_1226 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [13, 16, 17], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1225

theorem s_Q3_adj_p_1227 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [13, 16, 17], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]]) 19 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1226

theorem s_Q3_adj_p_1228 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 21 :=
  have hn : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 1 false = [[9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hr1_1 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 1 true = [[2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_1 : isNormCNF [[2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 2 false = [[11, 12], [1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_2 : isNormCNF [[11, 12], [1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 2 true = [[1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_2 : isNormCNF [[1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 3 false = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_3 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 3 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_3 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 4 false = [[14, 15], [1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_4 : isNormCNF [[14, 15], [1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 4 true = [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_4 : isNormCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 5 false = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [10, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_5 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [10, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 5 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_5 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 6 false = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [12, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] := rfl
  have hn0_6 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [12, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 6 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] := rfl
  have hn1_6 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 7 false = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [13, 16, 17], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]] := rfl
  have hn0_7 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [13, 16, 17], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 7 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]] := rfl
  have hn1_7 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 9 false = [[1, 10], [2, 11, 12], [3, 11, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[1, 10], [2, 11, 12], [3, 11, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 9 true = [[2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 10 false = [[1, 9], [2, 11, 12], [4, 14, 15], [5, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1, 9], [2, 11, 12], [4, 14, 15], [5, 14, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 10 true = [[2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 11 false = [[2, 12], [1, 9, 10], [3, 9, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[2, 12], [1, 9, 10], [3, 9, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 11 true = [[1, 9, 10], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[1, 9, 10], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 12 false = [[2, 11], [1, 9, 10], [4, 14, 15], [6, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[2, 11], [1, 9, 10], [4, 14, 15], [6, 15, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 12 true = [[1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 9, 10], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 13 false = [[1, 9, 10], [2, 11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11], [4, 14, 15], [7, 16, 17], [5, 10, 14, 16], [6, 12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 13 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 14 false = [[4, 15], [1, 9, 10], [2, 11, 12], [5, 10, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[4, 15], [1, 9, 10], [2, 11, 12], [5, 10, 16], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 14 true = [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [6, 12, 15, 17], [7, 13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 15 false = [[4, 14], [1, 9, 10], [2, 11, 12], [6, 12, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[4, 14], [1, 9, 10], [2, 11, 12], [6, 12, 17], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 15 true = [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [5, 10, 14, 16], [7, 13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 16 false = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14], [7, 13, 17], [3, 9, 11, 13], [6, 12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [5, 10, 14], [7, 13, 17], [3, 9, 11, 13], [6, 12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 16 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [6, 12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 17 false = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [6, 12, 15], [7, 13, 16], [3, 9, 11, 13], [5, 10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [6, 12, 15], [7, 13, 16], [3, 9, 11, 13], [5, 10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]] 17 true = [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[1, 9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_15 hr0_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_15 hr1_1 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_15 hr1_1 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_205) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_236)) forall_mem_nil))))))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km4 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_13 hr0_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_13 hr1_2 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_15 hr0_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_15 hr1_2 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_15 hr1_2 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_16 hr0_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_16 hr1_2 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_16 hr1_2 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn1_17 hr0_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_442) (fg_km1_d2 hn hn0_17 hr1_2 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472) (fg_km1_d2 hn hn1_17 hr1_2 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_472)) forall_mem_nil)))))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km4 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_12 hr0_3 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_12 hr1_3 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km4 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_14 hr0_3 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_14 hr1_3 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_3 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_15 hr0_3 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_15 hr1_3 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_15 hr1_3 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_3 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_16 hr0_3 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_16 hr1_3 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_16 hr1_3 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_3 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn1_17 hr0_3 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_628) (fg_km1_d2 hn hn0_17 hr1_3 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720) (fg_km1_d2 hn hn1_17 hr1_3 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_720)) forall_mem_nil))))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km4 hn hn1_4 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_800) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_829)) forall_mem_nil)))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km4 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km4 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_5 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_15 hr0_5 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_15 hr1_5 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_15 hr1_5 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_5 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_16 hr1_5 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km4 hn hn1_5 hr1_5 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_5 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn1_17 hr0_5 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_971) (fg_km1_d2 hn hn0_17 hr1_5 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051) (fg_km1_d2 hn hn1_17 hr1_5 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1051)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_15 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km4 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Q3_adj_p_1119) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1176) (fg_km4 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d2 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_7 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km4 hn hn1_7 hr1_7 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_Q3_adj_p_1227) (fg_km2_d2 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km4 hn hn1_7 hr1_7 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_345)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_441)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_558)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_626)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_797)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_899)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_967)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1221) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_1114)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_1229 : FcLB (evalCNF [[1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [4, 8, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 22 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1228

theorem s_Q3_adj_p_1230 : FcLB (evalCNF [[0, 8], [1, 9, 10], [2, 11, 12], [3, 9, 11, 13], [4, 8, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 23 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1229

end FcKernel.Certs
