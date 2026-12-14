import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_c0
import FcKernel.Certs.COVER_Q3_c1
import FcKernel.Certs.COVER_Q3_c2
import FcKernel.Certs.COVER_Q3_c3

namespace FcKernel.Certs

theorem s_COVER_Q3_1000 : FcLB (evalCNF [[8], [5, 6], [7, 11], [6, 9, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_930

theorem s_COVER_Q3_1001 : FcLB (evalCNF [[2], [8], [5, 6], [7, 11], [6, 9, 11]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1000

theorem s_COVER_Q3_1002 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_991 s_COVER_Q3_993 s_COVER_Q3_996 s_COVER_Q3_999 s_COVER_Q3_1001

theorem s_COVER_Q3_1003 : FcLB (evalCNF [[5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_939

theorem s_COVER_Q3_1004 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1003

theorem s_COVER_Q3_1005 : FcLB (evalCNF [[0, 2], [2, 8], [3, 7], [4, 8], [0, 3, 4]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_883 s_COVER_Q3_884

theorem s_COVER_Q3_1006 : FcLB (evalCNF [[3, 7], [4, 8], [0, 3, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1007 : FcLB (evalCNF [[3, 7], [4, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_890

theorem s_COVER_Q3_1008 : FcLB (evalCNF [[0], [3, 7], [4, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1007

theorem s_COVER_Q3_1009 : FcLB (evalCNF [[0, 2], [3, 7], [4, 8], [0, 3, 4]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1006 s_COVER_Q3_887 s_COVER_Q3_1008 s_COVER_Q3_895 s_COVER_Q3_896

theorem s_COVER_Q3_1010 : FcLB (evalCNF [[0, 2], [3, 7], [4, 8], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1005 s_COVER_Q3_1009

theorem s_COVER_Q3_1011 : FcLB (evalCNF [[0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1010

theorem s_COVER_Q3_1012 : FcLB (evalCNF [[6], [0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1011

theorem s_COVER_Q3_1013 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1014 : FcLB (evalCNF [[9], [0, 2], [0, 4], [4, 8]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1013

theorem s_COVER_Q3_1015 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1016 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [9, 11], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1014 s_COVER_Q3_1015

theorem s_COVER_Q3_1017 : FcLB (evalCNF [[4, 8], [9, 11], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1018 : FcLB (evalCNF [[4], [9, 11]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_163

theorem s_COVER_Q3_1019 : FcLB (evalCNF [[4, 8], [9, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1018

theorem s_COVER_Q3_1020 : FcLB (evalCNF [[2], [4, 8], [9, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1019

theorem s_COVER_Q3_1021 : FcLB (evalCNF [[0, 2], [4, 8], [9, 11], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1017 s_COVER_Q3_699 s_COVER_Q3_1020 s_COVER_Q3_702 s_COVER_Q3_170

theorem s_COVER_Q3_1022 : FcLB (evalCNF [[0, 2], [4, 8], [9, 11], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1016 s_COVER_Q3_1021

theorem s_COVER_Q3_1023 : FcLB (evalCNF [[0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1022

theorem s_COVER_Q3_1024 : FcLB (evalCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1023

theorem s_COVER_Q3_1025 : FcLB (evalCNF [[5], [0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1023

theorem s_COVER_Q3_1026 : FcLB (evalCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1011

theorem s_COVER_Q3_1027 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1014 s_COVER_Q3_1015

theorem s_COVER_Q3_1028 : FcLB (evalCNF [[0, 2], [6, 9], [2, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1029 : FcLB (evalCNF [[0], [6, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_367

theorem s_COVER_Q3_1030 : FcLB (evalCNF [[0, 2], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1029

theorem s_COVER_Q3_1031 : FcLB (evalCNF [[8], [0, 2], [6, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1030

theorem s_COVER_Q3_1032 : FcLB (evalCNF [[0, 2], [4, 8], [6, 9], [2, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_465 s_COVER_Q3_1028 s_COVER_Q3_469 s_COVER_Q3_1031 s_COVER_Q3_472

theorem s_COVER_Q3_1033 : FcLB (evalCNF [[0, 2], [4, 8], [6, 9], [0, 3, 4], [2, 8, 9]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1027 s_COVER_Q3_1032

theorem s_COVER_Q3_1034 : FcLB (evalCNF [[0, 2], [4, 8], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1033

theorem s_COVER_Q3_1035 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1034

theorem s_COVER_Q3_1036 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_483

theorem s_COVER_Q3_1037 : FcLB (evalCNF [[3, 4], [4, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_27

theorem s_COVER_Q3_1038 : FcLB (evalCNF [[2], [3, 4], [4, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1037

theorem s_COVER_Q3_1039 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_686

theorem s_COVER_Q3_1040 : FcLB (evalCNF [[8], [0, 2], [0, 3], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1039

theorem s_COVER_Q3_1041 : FcLB (evalCNF [[2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1042 : FcLB (evalCNF [[0, 2], [2, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1043 : FcLB (evalCNF [[2], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_26

theorem s_COVER_Q3_1044 : FcLB (evalCNF [[2, 8], [5, 6], [6, 11], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1043

theorem s_COVER_Q3_1045 : FcLB (evalCNF [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 4) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1038 s_COVER_Q3_1040 s_COVER_Q3_1041 s_COVER_Q3_1042 s_COVER_Q3_1044

theorem s_COVER_Q3_1046 : FcLB (evalCNF [[3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_39

theorem s_COVER_Q3_1047 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1046

theorem s_COVER_Q3_1048 : FcLB (evalCNF [[2], [3, 4], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_39

theorem s_COVER_Q3_1049 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1048

theorem s_COVER_Q3_1050 : FcLB (evalCNF [[4], [5, 6], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_28

theorem s_COVER_Q3_1051 : FcLB (evalCNF [[4, 8], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1050

theorem s_COVER_Q3_1052 : FcLB (evalCNF [[0], [4, 8], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1051

theorem s_COVER_Q3_1053 : FcLB (evalCNF [[0], [5, 6], [7, 11], [3, 5, 7]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_28

theorem s_COVER_Q3_1054 : FcLB (evalCNF [[0, 2], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1053

theorem s_COVER_Q3_1055 : FcLB (evalCNF [[4], [0, 2], [5, 6], [7, 11], [3, 5, 7]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1054

theorem s_COVER_Q3_1056 : FcLB (evalCNF [[0], [4], [5, 6], [7, 11], [3, 5, 7]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1050

theorem s_COVER_Q3_1057 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]]) 11 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1047 s_COVER_Q3_1049 s_COVER_Q3_1052 s_COVER_Q3_1055 s_COVER_Q3_1056

theorem s_COVER_Q3_1058 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]]) 14 :=
  have hn : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 0 false = [[2], [3, 4], [4, 8], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 0 true = [[4, 8], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 false = [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [4, 8], [5, 6], [7, 11], [8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 2 true = [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_2 : isNormCNF [[4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 false = [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [4, 8], [5, 6], [5, 7], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 3 true = [[0, 2], [4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 false = [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_4 : isNormCNF [[8], [0, 2], [0, 3], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 4 true = [[0, 2], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [5, 6], [7, 11], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 false = [[6], [0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [3, 7], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 5 true = [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 false = [[5], [0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [4, 8], [7, 11], [9, 11], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 6 true = [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [4, 8], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 false = [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 2], [3, 5], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 7 true = [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 false = [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [0, 2], [2, 9], [5, 6], [7, 11], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 8 true = [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 false = [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [2, 8], [4, 8], [5, 6], [6, 11], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 9 true = [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 false = [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] 11 true = [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [4, 8], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_452) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_978) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_978)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_979) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_980) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_980)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_989) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1002)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_807) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1004)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1012) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1024)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1025) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1026)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1035) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1035) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_917) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1035) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1035)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1036) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_957) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1036) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1036)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1045) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1045) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1057) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1057)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1059 : FcLB (evalCNF [[5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_615

theorem s_COVER_Q3_1060 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1059

theorem s_COVER_Q3_1061 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1060

theorem s_COVER_Q3_1062 : FcLB (evalCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1060

theorem s_COVER_Q3_1063 : FcLB (evalCNF [[5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_496

theorem s_COVER_Q3_1064 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]]) 12 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_681

theorem s_COVER_Q3_1065 : FcLB (evalCNF [[0, 2], [0, 3], [3, 7], [7, 10], [8, 10], [2, 8, 9]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_726

theorem s_COVER_Q3_1066 : FcLB (evalCNF [[0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1065

theorem s_COVER_Q3_1067 : FcLB (evalCNF [[6], [0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1066

theorem s_COVER_Q3_1068 : FcLB (evalCNF [[0, 2], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1033

theorem s_COVER_Q3_1069 : FcLB (evalCNF [[0, 2], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1068

theorem s_COVER_Q3_1070 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1071 : FcLB (evalCNF [[0, 2], [0, 4], [4, 8, 10]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1013

theorem s_COVER_Q3_1072 : FcLB (evalCNF [[0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1070 s_COVER_Q3_1071

theorem s_COVER_Q3_1073 : FcLB (evalCNF [[7], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1072

theorem s_COVER_Q3_1074 : FcLB (evalCNF [[0, 2], [0, 4], [7, 10], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1072

theorem s_COVER_Q3_1075 : FcLB (evalCNF [[0, 2], [0, 4], [5, 7], [7, 10], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1073 s_COVER_Q3_1074

theorem s_COVER_Q3_1076 : FcLB (evalCNF [[0, 2], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1075

theorem s_COVER_Q3_1077 : FcLB (evalCNF [[6], [0, 2], [0, 4], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1072

theorem s_COVER_Q3_1078 : FcLB (evalCNF [[0, 2], [0, 4], [6, 9], [2, 8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1072

theorem s_COVER_Q3_1079 : FcLB (evalCNF [[0, 2], [0, 4], [5, 6], [6, 9], [2, 8, 9], [4, 8, 10]]) 10 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1077 s_COVER_Q3_1078

theorem s_COVER_Q3_1080 : FcLB (evalCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1079

theorem s_COVER_Q3_1081 : FcLB (evalCNF [[0, 2], [0, 3], [2, 8], [7, 10], [8, 10], [3, 5, 7]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_726

theorem s_COVER_Q3_1082 : FcLB (evalCNF [[0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1081

theorem s_COVER_Q3_1083 : FcLB (evalCNF [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1082

theorem s_COVER_Q3_1084 : FcLB (evalCNF [[0, 2], [5, 6], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_590

theorem s_COVER_Q3_1085 : FcLB (evalCNF [[0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1033

theorem s_COVER_Q3_1086 : FcLB (evalCNF [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1085

theorem s_COVER_Q3_1087 : FcLB (evalCNF [[0, 2], [0, 3], [5, 6], [6, 9], [2, 8, 9], [3, 5, 7]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_919

theorem s_COVER_Q3_1088 : FcLB (evalCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [3, 5, 7]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1087

theorem s_COVER_Q3_1089 : FcLB (evalCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]]) 14 :=
  have hn : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 0 false = [[2], [3, 4], [5, 6], [6, 9], [7, 10], [3, 5, 7], [4, 8, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 0 true = [[5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 false = [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_2 : isNormCNF [[0], [5, 6], [6, 9], [7, 10], [8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 2 true = [[5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 false = [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 3 true = [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 false = [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [5, 6], [6, 9], [7, 10], [8, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 4 true = [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [2, 8, 9], [3, 5, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 false = [[6], [0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [3, 7], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 5 true = [[0, 2], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 false = [[5], [9], [0, 2], [7, 10], [0, 3, 4], [4, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[5], [9], [0, 2], [7, 10], [0, 3, 4], [4, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 6 true = [[0, 2], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 false = [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_7 : isNormCNF [[10], [0, 2], [3, 5], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 7 true = [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [4, 8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 false = [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 8 true = [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [3, 5, 7]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 false = [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 2], [2, 8], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 9 true = [[0, 2], [5, 6], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [5, 6], [7, 10], [0, 3, 4], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 false = [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] := rfl
  have hn0_10 : isNormCNF [[7], [0, 2], [4, 8], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] 10 true = [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [3, 5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [5, 6], [6, 9], [0, 3, 4], [2, 8, 9], [3, 5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_497) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1061)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1062) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1063)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km3 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1083) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1064) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1086) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1088)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km3 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_824)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1083) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_824) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1086) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1088)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1067) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1069)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1083) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1084) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1086) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1088) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1076)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_921) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1080)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1083) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1084)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_959) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1086) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1088)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1083) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1083) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1084) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1084)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1090 : FcLB (evalCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 16 :=
  have hn : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[2], [3, 4], [5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr1_0 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 6], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_2 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 false = [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[0], [5, 6], [8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 2 true = [[5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 false = [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0, 2], [0, 4], [5, 6], [5, 7], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 3 true = [[0, 2], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [5, 6], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [0, 3], [5, 6], [8, 10], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 2], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 2], [5, 6], [2, 8, 9], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[6], [0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [0, 2], [3, 7], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[5], [0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [0, 2], [9, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 2], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 2], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 2], [3, 5], [5, 6], [10, 11], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [2, 9], [4, 10], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[0, 2], [2, 8], [5, 6], [6, 11], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [3, 5, 7], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 2], [4, 8], [5, 6], [7, 11], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 2], [5, 6], [6, 9], [7, 10], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 2], [5, 6], [0, 3, 4], [2, 8, 9], [3, 5, 7], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_43) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_634) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_634)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_635) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_636) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_636)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km4 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km4 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km4 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km5 hn hn1_9 hr1_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_963 rfl (le_of_ble rfl) s_COVER_Q3_683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_683) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089) (fg_km4 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km3 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km3 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_825) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089) (fg_km3 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_825)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_868) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_868) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_868) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_868) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_868) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_846) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_868) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_868)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_870) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_870) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_870) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_870) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_869) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_870) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_870)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_924)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_924) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_924)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_960)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_960) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_960)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_961) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089) (fg_km4 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1089) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1058)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1091 : FcLB (evalCNF [[8, 9], [1, 5, 6], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_633

theorem s_COVER_Q3_1092 : FcLB (evalCNF [[8, 9], [0, 3, 4], [3, 5, 7], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 13 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_86

theorem s_COVER_Q3_1093 : FcLB (evalCNF [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_617

theorem s_COVER_Q3_1094 : FcLB (evalCNF [[0, 4], [8, 9], [9, 11], [10, 11], [4, 8, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_69 s_COVER_Q3_70

theorem s_COVER_Q3_1095 : FcLB (evalCNF [[0, 4], [10, 11], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1096 : FcLB (evalCNF [[0], [10, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_75

theorem s_COVER_Q3_1097 : FcLB (evalCNF [[0, 4], [10, 11]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1096

theorem s_COVER_Q3_1098 : FcLB (evalCNF [[8], [0, 4], [10, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1097

theorem s_COVER_Q3_1099 : FcLB (evalCNF [[0, 4], [8, 9], [10, 11], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_72 s_COVER_Q3_1095 s_COVER_Q3_78 s_COVER_Q3_1098 s_COVER_Q3_82

theorem s_COVER_Q3_1100 : FcLB (evalCNF [[0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1094 s_COVER_Q3_1099

theorem s_COVER_Q3_1101 : FcLB (evalCNF [[0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1100

theorem s_COVER_Q3_1102 : FcLB (evalCNF [[0, 4], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1101

theorem s_COVER_Q3_1103 : FcLB (evalCNF [[5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_617

theorem s_COVER_Q3_1104 : FcLB (evalCNF [[5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_616

theorem s_COVER_Q3_1105 : FcLB (evalCNF [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1104

theorem s_COVER_Q3_1106 : FcLB (evalCNF [[0, 1], [5, 7], [6, 11], [7, 11], [1, 5, 6]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_114 s_COVER_Q3_115

theorem s_COVER_Q3_1107 : FcLB (evalCNF [[0, 1], [6, 11], [1, 5, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1108 : FcLB (evalCNF [[0], [6, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_120

theorem s_COVER_Q3_1109 : FcLB (evalCNF [[0, 1], [6, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1108

theorem s_COVER_Q3_1110 : FcLB (evalCNF [[5], [0, 1], [6, 11]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1109

theorem s_COVER_Q3_1111 : FcLB (evalCNF [[0, 1], [5, 7], [6, 11], [1, 5, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_117 s_COVER_Q3_1107 s_COVER_Q3_123 s_COVER_Q3_1110 s_COVER_Q3_127

theorem s_COVER_Q3_1112 : FcLB (evalCNF [[0, 1], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1106 s_COVER_Q3_1111

theorem s_COVER_Q3_1113 : FcLB (evalCNF [[0, 1], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1112

theorem s_COVER_Q3_1114 : FcLB (evalCNF [[0, 1], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1113

theorem s_COVER_Q3_1115 : FcLB (evalCNF [[4], [6, 9], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_606

theorem s_COVER_Q3_1116 : FcLB (evalCNF [[1], [4], [6, 9], [8, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1115

theorem s_COVER_Q3_1117 : FcLB (evalCNF [[1, 6], [4, 8], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1118 : FcLB (evalCNF [[0, 4], [4, 8], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1119 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1120 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1121 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [6, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1122 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1123 : FcLB (evalCNF [[6], [4, 8], [8, 9]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_56

theorem s_COVER_Q3_1124 : FcLB (evalCNF [[0], [6], [4, 8], [8, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1123

theorem s_COVER_Q3_1125 : FcLB (evalCNF [[1, 6], [6, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1126 : FcLB (evalCNF [[8], [1, 6], [6, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1125

theorem s_COVER_Q3_1127 : FcLB (evalCNF [[0], [8], [1, 6], [6, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1126

theorem s_COVER_Q3_1128 : FcLB (evalCNF [[0, 4], [4, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1129 : FcLB (evalCNF [[9], [0, 4], [4, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1128

theorem s_COVER_Q3_1130 : FcLB (evalCNF [[1], [9], [0, 4], [4, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1129

theorem s_COVER_Q3_1131 : FcLB (evalCNF [[0, 1], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1132 : FcLB (evalCNF [[9], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1131

theorem s_COVER_Q3_1133 : FcLB (evalCNF [[4], [9], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1132

theorem s_COVER_Q3_1134 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 0 false = [[1], [4], [6, 9], [8, 9]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [6, 9], [8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 0 true = [[1, 6], [4, 8], [6, 9], [8, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 1 false = [[0], [6], [4, 8], [8, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [4, 8], [8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 1 true = [[0, 4], [4, 8], [6, 9], [8, 9]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 8], [6, 9], [8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 4 false = [[0], [8], [1, 6], [6, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [8], [1, 6], [6, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 4 true = [[0, 1], [1, 6], [6, 9], [8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 6], [6, 9], [8, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 6 false = [[1], [9], [0, 4], [4, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [9], [0, 4], [4, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 6 true = [[0, 1], [0, 4], [4, 8], [8, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [4, 8], [8, 9]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 8 false = [[4], [9], [0, 1], [1, 6]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [0, 1], [1, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 8 true = [[0, 1], [0, 4], [1, 6], [6, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [1, 6], [6, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 9 false = [[6], [8], [0, 1], [0, 4]] := rfl
  have hn0_9 : isNormCNF [[6], [8], [0, 1], [0, 4]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 6], [4, 8], [6, 9], [8, 9]] 9 true = [[0, 1], [0, 4], [1, 6], [4, 8]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 6], [4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 6, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1116 rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1116 rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1116 rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1116 rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1121) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1116 rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1122) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1117)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1124 rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1124 rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1124 rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1121) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1124 rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1122) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1118)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1127 rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1127 rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1121) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1127 rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1122) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1119)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1130 rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1121) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1130 rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1122) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1120)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1133 rfl (le_of_ble rfl) s_COVER_Q3_1121) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1122) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1121) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1121)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1135 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [4, 8], [8, 9], [6, 9, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1134

theorem s_COVER_Q3_1136 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1135

theorem s_COVER_Q3_1137 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1136

theorem s_COVER_Q3_1138 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1101

theorem s_COVER_Q3_1139 : FcLB (evalCNF [[5, 7], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1140 : FcLB (evalCNF [[4], [5, 7], [7, 11], [8, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1139

theorem s_COVER_Q3_1141 : FcLB (evalCNF [[1], [4], [5, 7], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1140

theorem s_COVER_Q3_1142 : FcLB (evalCNF [[5, 7], [7, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1143 : FcLB (evalCNF [[8], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1142

theorem s_COVER_Q3_1144 : FcLB (evalCNF [[4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1143 s_COVER_Q3_1139

theorem s_COVER_Q3_1145 : FcLB (evalCNF [[1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1144

theorem s_COVER_Q3_1146 : FcLB (evalCNF [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1144

theorem s_COVER_Q3_1147 : FcLB (evalCNF [[7, 11], [8, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1148 : FcLB (evalCNF [[5], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1147

theorem s_COVER_Q3_1149 : FcLB (evalCNF [[1, 5], [5, 7], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1148 s_COVER_Q3_1139

theorem s_COVER_Q3_1150 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1149

theorem s_COVER_Q3_1151 : FcLB (evalCNF [[4], [7, 11], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1147

theorem s_COVER_Q3_1152 : FcLB (evalCNF [[0, 4], [4, 8], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1151 s_COVER_Q3_47

theorem s_COVER_Q3_1153 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [7, 11], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1152

theorem s_COVER_Q3_1154 : FcLB (evalCNF [[4, 8], [8, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1155 : FcLB (evalCNF [[0], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1154

theorem s_COVER_Q3_1156 : FcLB (evalCNF [[0, 4], [4, 8], [8, 9], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1157 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [8, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1155 s_COVER_Q3_1156

theorem s_COVER_Q3_1158 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1157

theorem s_COVER_Q3_1159 : FcLB (evalCNF [[1], [5, 7], [7, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1142

theorem s_COVER_Q3_1160 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1159 s_COVER_Q3_93

theorem s_COVER_Q3_1161 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11], [9, 11]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1160

theorem s_COVER_Q3_1162 : FcLB (evalCNF [[1, 5], [5, 7], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1163 : FcLB (evalCNF [[0], [1, 5], [5, 7], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1162

theorem s_COVER_Q3_1164 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1165 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1163 s_COVER_Q3_1164

theorem s_COVER_Q3_1166 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1165

theorem s_COVER_Q3_1167 : FcLB (evalCNF [[0, 4], [4, 8], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1168 : FcLB (evalCNF [[1], [0, 4], [4, 8], [8, 9]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1167

theorem s_COVER_Q3_1169 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1168 s_COVER_Q3_1120

theorem s_COVER_Q3_1170 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [8, 9]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1169

theorem s_COVER_Q3_1171 : FcLB (evalCNF [[5], [4, 8], [7, 11], [8, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_47

theorem s_COVER_Q3_1172 : FcLB (evalCNF [[0], [5], [4, 8], [7, 11], [8, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1171

theorem s_COVER_Q3_1173 : FcLB (evalCNF [[8], [1, 5], [5, 7], [7, 11], [9, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_93

theorem s_COVER_Q3_1174 : FcLB (evalCNF [[0], [8], [1, 5], [5, 7], [7, 11], [9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1173

theorem s_COVER_Q3_1175 : FcLB (evalCNF [[7], [0, 4], [4, 8], [8, 9], [9, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1156

theorem s_COVER_Q3_1176 : FcLB (evalCNF [[1], [7], [0, 4], [4, 8], [8, 9], [9, 11]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1175

theorem s_COVER_Q3_1177 : FcLB (evalCNF [[11], [0, 1], [0, 4], [4, 8], [8, 9]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1120

theorem s_COVER_Q3_1178 : FcLB (evalCNF [[5], [11], [0, 1], [0, 4], [4, 8], [8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1177

theorem s_COVER_Q3_1179 : FcLB (evalCNF [[9], [0, 1], [1, 5], [5, 7], [7, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1164

theorem s_COVER_Q3_1180 : FcLB (evalCNF [[4], [9], [0, 1], [1, 5], [5, 7], [7, 11]]) 7 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1179

theorem s_COVER_Q3_1181 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1182 : FcLB (evalCNF [[11], [0, 1], [0, 4], [1, 5], [5, 7]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1181

theorem s_COVER_Q3_1183 : FcLB (evalCNF [[8], [11], [0, 1], [0, 4], [1, 5], [5, 7]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1182

theorem s_COVER_Q3_1184 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]]) 11 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 0 false = [[1], [4], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 0 true = [[1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 1 false = [[0], [5], [4, 8], [7, 11], [8, 9], [9, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [4, 8], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 1 true = [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 4 false = [[0], [8], [1, 5], [5, 7], [7, 11], [9, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [8], [1, 5], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 4 true = [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 5], [5, 7], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 5 false = [[1], [7], [0, 4], [4, 8], [8, 9], [9, 11]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [0, 4], [4, 8], [8, 9], [9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 5 true = [[0, 1], [0, 4], [4, 8], [7, 11], [8, 9], [9, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [4, 8], [7, 11], [8, 9], [9, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 7 false = [[5], [11], [0, 1], [0, 4], [4, 8], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [11], [0, 1], [0, 4], [4, 8], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 7 true = [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9], [9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [8, 9], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 8 false = [[4], [9], [0, 1], [1, 5], [5, 7], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[4], [9], [0, 1], [1, 5], [5, 7], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 8 true = [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7], [7, 11], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 9 false = [[8], [11], [0, 1], [0, 4], [1, 5], [5, 7]] := rfl
  have hn0_9 : isNormCNF [[8], [11], [0, 1], [0, 4], [1, 5], [5, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 9 true = [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 11 false = [[7], [9], [0, 1], [0, 4], [1, 5], [4, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [9], [0, 1], [0, 4], [1, 5], [4, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [7, 11], [8, 9], [9, 11]] 11 true = [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [8, 9]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 8], [5, 7], [8, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1141 rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1145)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1172 rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1172 rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1172 rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1172 rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1172 rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1172 rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1146)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1174 rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1174 rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1174 rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1174 rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1174 rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1150)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1176 rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1176 rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1176 rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1176 rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1178 rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1178 rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1178 rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1158)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1180 rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1180 rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1161)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1183 rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1170) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1166)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1185 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1184

theorem s_COVER_Q3_1186 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1100

theorem s_COVER_Q3_1187 : FcLB (evalCNF [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1186

theorem s_COVER_Q3_1188 : FcLB (evalCNF [[0, 1], [0, 4], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1136

theorem s_COVER_Q3_1189 : FcLB (evalCNF [[4], [5, 7], [7, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_612

theorem s_COVER_Q3_1190 : FcLB (evalCNF [[1], [4], [5, 7], [7, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1189

theorem s_COVER_Q3_1191 : FcLB (evalCNF [[1, 5], [4, 10], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1192 : FcLB (evalCNF [[0, 1], [1, 5], [5, 7], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1193 : FcLB (evalCNF [[0, 1], [0, 4], [4, 10], [7, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1194 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1195 : FcLB (evalCNF [[4, 10], [7, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1196 : FcLB (evalCNF [[5], [4, 10], [7, 10]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1195

theorem s_COVER_Q3_1197 : FcLB (evalCNF [[0], [5], [4, 10], [7, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1196

theorem s_COVER_Q3_1198 : FcLB (evalCNF [[10], [1, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_107

theorem s_COVER_Q3_1199 : FcLB (evalCNF [[0], [10], [1, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1198

theorem s_COVER_Q3_1200 : FcLB (evalCNF [[7], [0, 4], [4, 10]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_858

theorem s_COVER_Q3_1201 : FcLB (evalCNF [[1], [7], [0, 4], [4, 10]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1200

theorem s_COVER_Q3_1202 : FcLB (evalCNF [[0, 1], [0, 4]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Q3_1203 : FcLB (evalCNF [[10], [0, 1], [0, 4]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1202

theorem s_COVER_Q3_1204 : FcLB (evalCNF [[5], [10], [0, 1], [0, 4]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1203

theorem s_COVER_Q3_1205 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 0 false = [[1], [4], [5, 7], [7, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 7], [7, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 0 true = [[1, 5], [4, 10], [5, 7], [7, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 1 false = [[0], [5], [4, 10], [7, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [5], [4, 10], [7, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 1 true = [[0, 4], [4, 10], [5, 7], [7, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [4, 10], [5, 7], [7, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 4 false = [[0], [10], [1, 5], [5, 7]] := rfl
  have hn0_4 : isNormCNF [[0], [10], [1, 5], [5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 4 true = [[0, 1], [1, 5], [5, 7], [7, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 5], [5, 7], [7, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 5 false = [[1], [7], [0, 4], [4, 10]] := rfl
  have hn0_5 : isNormCNF [[1], [7], [0, 4], [4, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 5 true = [[0, 1], [0, 4], [4, 10], [7, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [4, 10], [7, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 7 false = [[5], [10], [0, 1], [0, 4]] := rfl
  have hn0_7 : isNormCNF [[5], [10], [0, 1], [0, 4]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 7 true = [[0, 1], [0, 4], [1, 5], [4, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [1, 5], [4, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 10 false = [[4], [7], [0, 1], [1, 5]] := rfl
  have hn0_10 : isNormCNF [[4], [7], [0, 1], [1, 5]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10]] 10 true = [[0, 1], [0, 4], [1, 5], [5, 7]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1190 rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1190 rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1190 rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1190 rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1194) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1190 rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1181) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1191)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1197 rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_678)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1197 rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_678)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1197 rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1194) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_678)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1197 rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1181) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_678) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_678)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1199 rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1199 rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1194) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1199 rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1181) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1192)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1201 rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1194) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1201 rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1181) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1193)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1204 rfl (le_of_ble rfl) s_COVER_Q3_1194) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1181) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1194) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1194)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1206 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [4, 10], [5, 7], [7, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1205

theorem s_COVER_Q3_1207 : FcLB (evalCNF [[0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1206

theorem s_COVER_Q3_1208 : FcLB (evalCNF [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1207

theorem s_COVER_Q3_1209 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1113

theorem s_COVER_Q3_1210 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1112

theorem s_COVER_Q3_1211 : FcLB (evalCNF [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1210

theorem s_COVER_Q3_1212 : FcLB (evalCNF [[0, 1], [0, 4], [1, 5], [5, 7], [4, 8, 10], [7, 10, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1206

theorem s_COVER_Q3_1213 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [4, 8, 10], [7, 10, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1212

theorem s_COVER_Q3_1214 : FcLB (evalCNF [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]]) 12 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1184

theorem s_COVER_Q3_1215 : FcLB (evalCNF [[0], [5, 6], [5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1059

theorem s_COVER_Q3_1216 : FcLB (evalCNF [[0, 1], [0, 4], [1, 6], [6, 9], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1134

theorem s_COVER_Q3_1217 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 6], [6, 9], [8, 9], [4, 8, 10]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1216

theorem s_COVER_Q3_1218 : FcLB (evalCNF [[6, 9], [8, 9], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1219 : FcLB (evalCNF [[7], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1218

theorem s_COVER_Q3_1220 : FcLB (evalCNF [[5, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1219 s_COVER_Q3_597

theorem s_COVER_Q3_1221 : FcLB (evalCNF [[5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1220

theorem s_COVER_Q3_1222 : FcLB (evalCNF [[0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1221

theorem s_COVER_Q3_1223 : FcLB (evalCNF [[0, 4], [8, 9], [4, 8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1224 : FcLB (evalCNF [[0], [8, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_504

theorem s_COVER_Q3_1225 : FcLB (evalCNF [[0, 4], [8, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1224

theorem s_COVER_Q3_1226 : FcLB (evalCNF [[10], [0, 4], [8, 9]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1225

theorem s_COVER_Q3_1227 : FcLB (evalCNF [[0, 4], [7, 10], [8, 9], [4, 8, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_499 s_COVER_Q3_1223 s_COVER_Q3_502 s_COVER_Q3_1226 s_COVER_Q3_509

theorem s_COVER_Q3_1228 : FcLB (evalCNF [[0, 4], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1227

theorem s_COVER_Q3_1229 : FcLB (evalCNF [[0, 1], [0, 4], [6, 9], [7, 10], [8, 9], [4, 8, 10]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1228

theorem s_COVER_Q3_1230 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]]) 12 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_1215 s_COVER_Q3_1217 s_COVER_Q3_1222 s_COVER_Q3_1229 s_COVER_Q3_1228

theorem s_COVER_Q3_1231 : FcLB (evalCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]]) 14 :=
  have hn : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 false = [[1], [4], [5, 7], [8, 9], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [4], [5, 7], [8, 9], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 0 true = [[5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 false = [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 1 true = [[0, 4], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 4], [5, 7], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 false = [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[0], [5, 7], [8, 9], [8, 10], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 4 true = [[0, 1], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 false = [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 1], [0, 4], [1, 6], [8, 9], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 5 true = [[0, 1], [0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 4], [8, 9], [4, 8, 10], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 false = [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [0, 4], [1, 5], [5, 7], [8, 9], [9, 11], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 6 true = [[0, 1], [0, 4], [5, 7], [8, 9], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 false = [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 1], [0, 4], [8, 9], [10, 11], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 7 true = [[0, 1], [0, 4], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 4], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 false = [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[9], [0, 1], [0, 4], [4, 10], [5, 7], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 8 true = [[0, 1], [0, 4], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [6, 9, 11], [7, 10, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 false = [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [0, 1], [0, 4], [5, 7], [6, 11], [1, 5, 6], [7, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 9 true = [[0, 1], [0, 4], [5, 7], [1, 5, 6], [4, 8, 10], [7, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 4], [5, 7], [1, 5, 6], [4, 8, 10], [7, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 false = [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [0, 4], [4, 8], [5, 7], [7, 11], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 10 true = [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [6, 9, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 false = [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn0_11 : isNormCNF [[0, 1], [0, 4], [5, 7], [6, 9], [7, 10], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10], [6, 9, 11], [7, 10, 11]] 11 true = [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 4], [5, 7], [8, 9], [1, 5, 6], [4, 8, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km4 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1211) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1213) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km4 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1103)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1093) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1102)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn1_11 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1105) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1114)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1137) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1138)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1211) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1185)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1187) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1188)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1208) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1209)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1211) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1211) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1213) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_1213)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1211) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1211) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1213) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1213)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1230) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Q3_1214)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_1232 : FcLB (evalCNF [[3], [6, 9], [7, 10], [8, 9], [8, 10]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_597

theorem s_COVER_Q3_1233 : FcLB (evalCNF [[1], [3], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1232

theorem s_COVER_Q3_1234 : FcLB (evalCNF [[3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1219 s_COVER_Q3_597

theorem s_COVER_Q3_1235 : FcLB (evalCNF [[1, 6], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1234

theorem s_COVER_Q3_1236 : FcLB (evalCNF [[0, 3], [3, 7], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1234

theorem s_COVER_Q3_1237 : FcLB (evalCNF [[7, 10], [8, 9], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1238 : FcLB (evalCNF [[6], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1237

theorem s_COVER_Q3_1239 : FcLB (evalCNF [[1, 6], [6, 9], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1238 s_COVER_Q3_597

theorem s_COVER_Q3_1240 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1239

theorem s_COVER_Q3_1241 : FcLB (evalCNF [[3], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1237

theorem s_COVER_Q3_1242 : FcLB (evalCNF [[3, 7], [7, 10], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1243 : FcLB (evalCNF [[0, 3], [3, 7], [7, 10], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1241 s_COVER_Q3_1242

theorem s_COVER_Q3_1244 : FcLB (evalCNF [[0, 1], [0, 3], [3, 7], [7, 10], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1243

theorem s_COVER_Q3_1245 : FcLB (evalCNF [[1], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1218

theorem s_COVER_Q3_1246 : FcLB (evalCNF [[1, 6], [6, 9], [8, 9], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_1247 : FcLB (evalCNF [[0, 1], [1, 6], [6, 9], [8, 9], [8, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_1245 s_COVER_Q3_1246

theorem s_COVER_Q3_1248 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [6, 9], [8, 9], [8, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_1247

theorem s_COVER_Q3_1249 : FcLB (evalCNF [[0, 3], [3, 7], [7, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
