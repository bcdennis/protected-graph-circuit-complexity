import FcKernel.CertHelpers
import FcKernel.Certs.M8_rng_p_c0
import FcKernel.Certs.M8_rng_p_c1
import FcKernel.Certs.M8_rng_p_c2
import FcKernel.Certs.M8_rng_p_c3

namespace FcKernel.Certs

theorem s_M8_rng_p_1000 : FcLB (evalCNF [[8, 15], [9, 17], [8, 9, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1001 : FcLB (evalCNF [[8, 15], [9, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_639

theorem s_M8_rng_p_1002 : FcLB (evalCNF [[16], [8, 15], [9, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1001

theorem s_M8_rng_p_1003 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_402

theorem s_M8_rng_p_1004 : FcLB (evalCNF [[9, 17], [13, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1003

theorem s_M8_rng_p_1005 : FcLB (evalCNF [[8], [9, 17], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1004

theorem s_M8_rng_p_1006 : FcLB (evalCNF [[8], [16], [9, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_972

theorem s_M8_rng_p_1007 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1000 s_M8_rng_p_966 s_M8_rng_p_1002 s_M8_rng_p_1005 s_M8_rng_p_1006

theorem s_M8_rng_p_1008 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_999 s_M8_rng_p_1007

theorem s_M8_rng_p_1009 : FcLB (evalCNF [[8, 15], [9, 17], [13, 16], [8, 9, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_996 s_M8_rng_p_1008

theorem s_M8_rng_p_1010 : FcLB (evalCNF [[8, 15], [13, 16], [8, 9, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 12 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1009

theorem s_M8_rng_p_1011 : FcLB (evalCNF [[8, 15], [13, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 14 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_963 s_M8_rng_p_1010

theorem s_M8_rng_p_1012 : FcLB (evalCNF [[4, 11], [8, 15], [13, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1011

theorem s_M8_rng_p_1013 : FcLB (evalCNF [[4, 11], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1014 : FcLB (evalCNF [[10, 17], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1015 : FcLB (evalCNF [[4, 11]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_432

theorem s_M8_rng_p_1016 : FcLB (evalCNF [[18], [4, 11]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1015

theorem s_M8_rng_p_1017 : FcLB (evalCNF [[4, 11], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1016

theorem s_M8_rng_p_1018 : FcLB (evalCNF [[10], [4, 11], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1017

theorem s_M8_rng_p_1019 : FcLB (evalCNF [[10, 17]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_116

theorem s_M8_rng_p_1020 : FcLB (evalCNF [[18], [10, 17]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1019

theorem s_M8_rng_p_1021 : FcLB (evalCNF [[10, 17], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1020

theorem s_M8_rng_p_1022 : FcLB (evalCNF [[11], [10, 17], [14, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1021

theorem s_M8_rng_p_1023 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_239

theorem s_M8_rng_p_1024 : FcLB (evalCNF [[11], [14, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1023

theorem s_M8_rng_p_1025 : FcLB (evalCNF [[10], [11], [14, 18]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1024

theorem s_M8_rng_p_1026 : FcLB (evalCNF [[4, 11], [10, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1013 s_M8_rng_p_1014 s_M8_rng_p_1018 s_M8_rng_p_1022 s_M8_rng_p_1025

theorem s_M8_rng_p_1027 : FcLB (evalCNF [[4, 11], [14, 18], [9, 10, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1026

theorem s_M8_rng_p_1028 : FcLB (evalCNF [[4, 11], [9, 16], [14, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1027

theorem s_M8_rng_p_1029 : FcLB (evalCNF [[10, 17], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1030 : FcLB (evalCNF [[11], [10, 17], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1029

theorem s_M8_rng_p_1031 : FcLB (evalCNF [[10, 17], [14, 17], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1032 : FcLB (evalCNF [[4, 11], [10, 17], [14, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1030 s_M8_rng_p_1031

theorem s_M8_rng_p_1033 : FcLB (evalCNF [[4, 11], [10, 17], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1034 : FcLB (evalCNF [[10, 17], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1035 : FcLB (evalCNF [[10], [4, 11]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1015

theorem s_M8_rng_p_1036 : FcLB (evalCNF [[4, 11], [10, 17]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1035

theorem s_M8_rng_p_1037 : FcLB (evalCNF [[18], [4, 11], [10, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1036

theorem s_M8_rng_p_1038 : FcLB (evalCNF [[10, 17], [14, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_438

theorem s_M8_rng_p_1039 : FcLB (evalCNF [[11], [10, 17], [14, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1038

theorem s_M8_rng_p_1040 : FcLB (evalCNF [[10, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_56

theorem s_M8_rng_p_1041 : FcLB (evalCNF [[11], [10, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1040

theorem s_M8_rng_p_1042 : FcLB (evalCNF [[11], [18], [10, 17]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1041

theorem s_M8_rng_p_1043 : FcLB (evalCNF [[4, 11], [10, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1033 s_M8_rng_p_1034 s_M8_rng_p_1037 s_M8_rng_p_1039 s_M8_rng_p_1042

theorem s_M8_rng_p_1044 : FcLB (evalCNF [[4, 11], [10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1032 s_M8_rng_p_1043

theorem s_M8_rng_p_1045 : FcLB (evalCNF [[4, 11], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1044

theorem s_M8_rng_p_1046 : FcLB (evalCNF [[9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_818

theorem s_M8_rng_p_1047 : FcLB (evalCNF [[4], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1046

theorem s_M8_rng_p_1048 : FcLB (evalCNF [[4, 11], [11, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1049 : FcLB (evalCNF [[13], [4, 11], [11, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1048

theorem s_M8_rng_p_1050 : FcLB (evalCNF [[4, 11], [11, 18], [13, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1051 : FcLB (evalCNF [[4, 11], [11, 18], [13, 14], [13, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1049 s_M8_rng_p_1050

theorem s_M8_rng_p_1052 : FcLB (evalCNF [[4, 11], [11, 18], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1051

theorem s_M8_rng_p_1053 : FcLB (evalCNF [[4, 11], [13, 16], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1052

theorem s_M8_rng_p_1054 : FcLB (evalCNF [[9, 16], [13, 16], [13, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1055 : FcLB (evalCNF [[9, 16], [9, 17], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1056 : FcLB (evalCNF [[9, 16], [13, 16], [9, 10, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1055

theorem s_M8_rng_p_1057 : FcLB (evalCNF [[9, 16], [13, 16], [9, 10, 17], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1054 s_M8_rng_p_1056

theorem s_M8_rng_p_1058 : FcLB (evalCNF [[4], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1057

theorem s_M8_rng_p_1059 : FcLB (evalCNF [[4, 11], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1058

theorem s_M8_rng_p_1060 : FcLB (evalCNF [[9, 10], [9, 16], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1061 : FcLB (evalCNF [[11], [9, 10], [9, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1060

theorem s_M8_rng_p_1062 : FcLB (evalCNF [[9, 10], [9, 16], [10, 11], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1063 : FcLB (evalCNF [[4, 11], [9, 10], [9, 16], [10, 11], [13, 16]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1061 s_M8_rng_p_1062

theorem s_M8_rng_p_1064 : FcLB (evalCNF [[4, 11], [9, 10], [9, 16], [13, 16], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1063

theorem s_M8_rng_p_1065 : FcLB (evalCNF [[4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1064

theorem s_M8_rng_p_1066 : FcLB (evalCNF [[9, 16], [9, 17], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1067 : FcLB (evalCNF [[14], [9, 16], [9, 17], [13, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1066

theorem s_M8_rng_p_1068 : FcLB (evalCNF [[9, 16], [9, 17], [13, 16], [14, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1067 s_M8_rng_p_337

theorem s_M8_rng_p_1069 : FcLB (evalCNF [[11], [9, 16], [9, 17], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1068

theorem s_M8_rng_p_1070 : FcLB (evalCNF [[9, 16], [9, 17], [11, 18], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1068

theorem s_M8_rng_p_1071 : FcLB (evalCNF [[4, 11], [9, 16], [9, 17], [11, 18], [13, 16], [14, 18], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1069 s_M8_rng_p_1070

theorem s_M8_rng_p_1072 : FcLB (evalCNF [[9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1046

theorem s_M8_rng_p_1073 : FcLB (evalCNF [[10, 17], [14, 17], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1074 : FcLB (evalCNF [[14, 17], [14, 18], [9, 10, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1073

theorem s_M8_rng_p_1075 : FcLB (evalCNF [[14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_90 s_M8_rng_p_1074

theorem s_M8_rng_p_1076 : FcLB (evalCNF [[4, 11], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1075

theorem s_M8_rng_p_1077 : FcLB (evalCNF [[16], [4, 11], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1076

theorem s_M8_rng_p_1078 : FcLB (evalCNF [[4, 11], [9, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1079 : FcLB (evalCNF [[16], [4, 11], [9, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1078

theorem s_M8_rng_p_1080 : FcLB (evalCNF [[4, 11], [9, 10], [9, 16], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1081 : FcLB (evalCNF [[4, 11], [9, 10], [9, 16], [10, 11], [13, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1079 s_M8_rng_p_1080

theorem s_M8_rng_p_1082 : FcLB (evalCNF [[4, 11], [9, 16], [10, 11], [13, 16], [9, 10, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1081

theorem s_M8_rng_p_1083 : FcLB (evalCNF [[14], [4, 11], [9, 16], [10, 11], [13, 16], [9, 10, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1082

theorem s_M8_rng_p_1084 : FcLB (evalCNF [[16], [4, 11], [10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1044

theorem s_M8_rng_p_1085 : FcLB (evalCNF [[10, 18], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_M8_rng_p_1086 : FcLB (evalCNF [[9], [10, 18], [14, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1085

theorem s_M8_rng_p_1087 : FcLB (evalCNF [[9], [13], [10, 18], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1086

theorem s_M8_rng_p_1088 : FcLB (evalCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 false = [[10], [16], [13, 14], [14, 18]] := rfl
  have hn0_9 : isNormCNF [[10], [16], [13, 14], [14, 18]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 9 true = [[10, 18], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_9 : isNormCNF [[10, 18], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 false = [[9], [18], [13, 14], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [18], [13, 14], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 10 true = [[9, 16], [13, 14], [13, 16], [14, 18]] := rfl
  have hn1_10 : isNormCNF [[9, 16], [13, 14], [13, 16], [14, 18]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 false = [[14], [16], [9, 10], [10, 18]] := rfl
  have hn0_13 : isNormCNF [[14], [16], [9, 10], [10, 18]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 13 true = [[9, 10], [9, 16], [10, 18], [14, 18]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 16], [10, 18], [14, 18]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 false = [[13], [18], [9, 10], [9, 16]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [9, 10], [9, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 14 true = [[9, 10], [9, 16], [10, 18], [13, 16]] := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 false = [[9], [13], [10, 18], [14, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [10, 18], [14, 18]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 16 true = [[9, 10], [10, 18], [13, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [10, 18], [13, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 false = [[10], [14], [9, 16], [13, 16]] := rfl
  have hn0_18 : isNormCNF [[10], [14], [9, 16], [13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 16], [10, 18], [13, 14], [13, 16], [14, 18]] 18 true = [[9, 10], [9, 16], [13, 14], [13, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 16], [13, 14], [13, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_168 rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_151)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_223 rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_213)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1087 rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_217 rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_211)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_220 rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1087 rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_212) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_214) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_214)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1089 : FcLB (evalCNF [[9, 10], [9, 16], [13, 14], [13, 16], [14, 18], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1088

theorem s_M8_rng_p_1090 : FcLB (evalCNF [[4, 11], [9, 10], [9, 16], [13, 14], [13, 16], [14, 18], [10, 11, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1089

theorem s_M8_rng_p_1091 : FcLB (evalCNF [[9, 16], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1057

theorem s_M8_rng_p_1092 : FcLB (evalCNF [[11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1091

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1093 : FcLB (evalCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 12 :=
  have hn : isNormCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_4 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 4 false = [[11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_4 : isNormCNF [[11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_4 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 4 true = [[9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_4 : isNormCNF [[9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_9 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 9 false = [[16], [4, 11], [10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] := rfl
  have hn0_9 : isNormCNF [[16], [4, 11], [10, 17], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr1_9 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 9 true = [[4, 11], [13, 16], [14, 18], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [13, 16], [14, 18], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_10 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 10 false = [[4, 11], [9, 16], [9, 17], [11, 18], [13, 16], [14, 18], [13, 14, 17]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [9, 16], [9, 17], [11, 18], [13, 16], [14, 18], [13, 14, 17]] = true := rfl
  have hr1_10 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 10 true = [[4, 11], [9, 16], [13, 16], [14, 18], [13, 14, 17]] := rfl
  have hn1_10 : isNormCNF [[4, 11], [9, 16], [13, 16], [14, 18], [13, 14, 17]] = true := rfl
  have hr0_11 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 11 false = [[4], [9, 16], [10, 18], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hr1_11 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 11 true = [[9, 16], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 16], [13, 16], [14, 18], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr0_13 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 13 false = [[16], [4, 11], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [4, 11], [14, 17], [14, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_13 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 13 true = [[4, 11], [9, 16], [14, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_13 : isNormCNF [[4, 11], [9, 16], [14, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_14 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 14 false = [[18], [4, 11], [9, 16], [13, 16], [13, 17], [9, 10, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [4, 11], [9, 16], [13, 16], [13, 17], [9, 10, 17]] = true := rfl
  have hr1_14 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 14 true = [[4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_16 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 16 false = [[9], [13], [4, 11], [14, 18], [10, 11, 18]] := rfl
  have hn0_16 : isNormCNF [[9], [13], [4, 11], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_16 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 16 true = [[4, 11], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_16 : isNormCNF [[4, 11], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_17 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 17 false = [[4, 11], [9, 10], [9, 16], [13, 14], [13, 16], [14, 18], [10, 11, 18]] := rfl
  have hn0_17 : isNormCNF [[4, 11], [9, 10], [9, 16], [13, 14], [13, 16], [14, 18], [10, 11, 18]] = true := rfl
  have hr1_17 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 17 true = [[4, 11], [9, 16], [13, 16], [14, 18], [10, 11, 18]] := rfl
  have hn1_17 : isNormCNF [[4, 11], [9, 16], [13, 16], [14, 18], [10, 11, 18]] = true := rfl
  have hr0_18 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 18 false = [[14], [4, 11], [9, 16], [10, 11], [13, 16], [9, 10, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [4, 11], [9, 16], [10, 11], [13, 16], [9, 10, 17]] = true := rfl
  have hr1_18 : restrictCNF [[4, 11], [9, 16], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] 18 true = [[4, 11], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[4, 11], [9, 16], [13, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [4, 9, 10, 11, 13, 14, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km4 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn1_16 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072) (fg_km1_d2 hn hn1_16 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1092) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1072)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1084) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1053)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1065)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km3 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1071) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1083) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1059)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1065)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km3 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1047) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1083) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1059)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1077) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1028)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1065) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1065)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1083) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1059) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1083) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1059)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_17 rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km3 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1083) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1059) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1045)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1090) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1083) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1059)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1094 : FcLB (evalCNF [[4, 11], [9, 16], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1093

theorem s_M8_rng_p_1095 : FcLB (evalCNF [[10, 17], [14, 15], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1096 : FcLB (evalCNF [[13, 16], [14, 15], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1097 : FcLB (evalCNF [[14], [10, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1019

theorem s_M8_rng_p_1098 : FcLB (evalCNF [[10, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1097

theorem s_M8_rng_p_1099 : FcLB (evalCNF [[13], [10, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1098

theorem s_M8_rng_p_1100 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_663

theorem s_M8_rng_p_1101 : FcLB (evalCNF [[13, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1100

theorem s_M8_rng_p_1102 : FcLB (evalCNF [[17], [13, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1101

theorem s_M8_rng_p_1103 : FcLB (evalCNF [[17], [14, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_709

theorem s_M8_rng_p_1104 : FcLB (evalCNF [[13], [17], [14, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1103

theorem s_M8_rng_p_1105 : FcLB (evalCNF [[10, 17], [13, 16], [14, 15], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1095 s_M8_rng_p_1096 s_M8_rng_p_1099 s_M8_rng_p_1102 s_M8_rng_p_1104

theorem s_M8_rng_p_1106 : FcLB (evalCNF [[11], [10, 17], [13, 16], [14, 15], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1105

theorem s_M8_rng_p_1107 : FcLB (evalCNF [[10, 11], [10, 17], [13, 16], [14, 15], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1105

theorem s_M8_rng_p_1108 : FcLB (evalCNF [[4, 11], [10, 11], [10, 17], [13, 16], [14, 15], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1106 s_M8_rng_p_1107

theorem s_M8_rng_p_1109 : FcLB (evalCNF [[4, 11], [10, 11], [13, 16], [14, 15], [9, 10, 17], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1108

theorem s_M8_rng_p_1110 : FcLB (evalCNF [[13, 16], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1111 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_480

theorem s_M8_rng_p_1112 : FcLB (evalCNF [[17], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1111

theorem s_M8_rng_p_1113 : FcLB (evalCNF [[9, 17], [13, 16], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1110 s_M8_rng_p_338 s_M8_rng_p_1112 s_M8_rng_p_992 s_M8_rng_p_993

theorem s_M8_rng_p_1114 : FcLB (evalCNF [[11], [9, 17], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1113

theorem s_M8_rng_p_1115 : FcLB (evalCNF [[9, 17], [11, 18], [13, 16], [14, 18], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1113

theorem s_M8_rng_p_1116 : FcLB (evalCNF [[4, 11], [9, 17], [11, 18], [13, 16], [14, 18], [13, 14, 17]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1114 s_M8_rng_p_1115

theorem s_M8_rng_p_1117 : FcLB (evalCNF [[4, 11], [9, 17], [11, 18], [13, 16], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1116

theorem s_M8_rng_p_1118 : FcLB (evalCNF [[4, 11], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1119 : FcLB (evalCNF [[4, 11], [9, 10], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1120 : FcLB (evalCNF [[4, 11], [14, 18]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1024

theorem s_M8_rng_p_1121 : FcLB (evalCNF [[10], [4, 11], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1120

theorem s_M8_rng_p_1122 : FcLB (evalCNF [[11], [9, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_421

theorem s_M8_rng_p_1123 : FcLB (evalCNF [[4, 11], [9, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1122

theorem s_M8_rng_p_1124 : FcLB (evalCNF [[18], [4, 11], [9, 10]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1123

theorem s_M8_rng_p_1125 : FcLB (evalCNF [[10], [18], [4, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1016

theorem s_M8_rng_p_1126 : FcLB (evalCNF [[4, 11], [9, 10], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1118 s_M8_rng_p_1119 s_M8_rng_p_1121 s_M8_rng_p_1124 s_M8_rng_p_1125

theorem s_M8_rng_p_1127 : FcLB (evalCNF [[13], [4, 11], [9, 10], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1126

theorem s_M8_rng_p_1128 : FcLB (evalCNF [[4, 11], [9, 10], [13, 14], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1126

theorem s_M8_rng_p_1129 : FcLB (evalCNF [[4, 11], [9, 10], [13, 14], [13, 16], [14, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1127 s_M8_rng_p_1128

theorem s_M8_rng_p_1130 : FcLB (evalCNF [[4, 11], [9, 10], [13, 14], [13, 16], [10, 11, 18], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1129

theorem s_M8_rng_p_1131 : FcLB (evalCNF [[4, 11], [10, 17], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1132 : FcLB (evalCNF [[4, 11], [15, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1133 : FcLB (evalCNF [[4, 11], [10, 17]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1041

theorem s_M8_rng_p_1134 : FcLB (evalCNF [[18], [4, 11], [10, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1133

theorem s_M8_rng_p_1135 : FcLB (evalCNF [[11], [15, 18]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_377

theorem s_M8_rng_p_1136 : FcLB (evalCNF [[4, 11], [15, 18]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1135

theorem s_M8_rng_p_1137 : FcLB (evalCNF [[10], [4, 11], [15, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1136

theorem s_M8_rng_p_1138 : FcLB (evalCNF [[10], [18], [4, 11]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1035

theorem s_M8_rng_p_1139 : FcLB (evalCNF [[4, 11], [10, 17], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1131 s_M8_rng_p_1132 s_M8_rng_p_1134 s_M8_rng_p_1137 s_M8_rng_p_1138

theorem s_M8_rng_p_1140 : FcLB (evalCNF [[13], [4, 11], [10, 17], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1139

theorem s_M8_rng_p_1141 : FcLB (evalCNF [[4, 11], [10, 17], [13, 17], [15, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1139

theorem s_M8_rng_p_1142 : FcLB (evalCNF [[4, 11], [10, 17], [13, 16], [13, 17], [15, 18], [10, 11, 18]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1140 s_M8_rng_p_1141

theorem s_M8_rng_p_1143 : FcLB (evalCNF [[4, 11], [13, 16], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1142

theorem s_M8_rng_p_1144 : FcLB (evalCNF [[4, 11], [9, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_441

theorem s_M8_rng_p_1145 : FcLB (evalCNF [[18], [4, 11], [9, 10]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1144

theorem s_M8_rng_p_1146 : FcLB (evalCNF [[4, 11], [9, 10], [15, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1119 s_M8_rng_p_1132 s_M8_rng_p_1145 s_M8_rng_p_1137 s_M8_rng_p_1138

theorem s_M8_rng_p_1147 : FcLB (evalCNF [[4, 11], [9, 10], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1146

theorem s_M8_rng_p_1148 : FcLB (evalCNF [[4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1147

theorem s_M8_rng_p_1149 : FcLB (evalCNF [[10, 18], [14, 17], [9, 10, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1150 : FcLB (evalCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_90 s_M8_rng_p_1149

theorem s_M8_rng_p_1151 : FcLB (evalCNF [[14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1150

theorem s_M8_rng_p_1152 : FcLB (evalCNF [[4, 11], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1151

theorem s_M8_rng_p_1153 : FcLB (evalCNF [[16], [4, 11], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1152

theorem s_M8_rng_p_1154 : FcLB (evalCNF [[13, 14], [13, 16], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1155 : FcLB (evalCNF [[11], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1154

theorem s_M8_rng_p_1156 : FcLB (evalCNF [[11, 18], [13, 14], [13, 16], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1157 : FcLB (evalCNF [[4, 11], [11, 18], [13, 14], [13, 16], [14, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1155 s_M8_rng_p_1156

theorem s_M8_rng_p_1158 : FcLB (evalCNF [[4, 11], [13, 14], [13, 16], [14, 18], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1157

theorem s_M8_rng_p_1159 : FcLB (evalCNF [[4, 11], [13, 16], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1158

theorem s_M8_rng_p_1160 : FcLB (evalCNF [[4, 11], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1159

theorem s_M8_rng_p_1161 : FcLB (evalCNF [[11], [10, 17], [14, 17], [14, 18]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1073

theorem s_M8_rng_p_1162 : FcLB (evalCNF [[10, 17], [14, 17], [14, 18], [10, 11, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1163 : FcLB (evalCNF [[4, 11], [10, 17], [14, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1161 s_M8_rng_p_1162

theorem s_M8_rng_p_1164 : FcLB (evalCNF [[4, 11], [10, 17], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1163 s_M8_rng_p_1026

theorem s_M8_rng_p_1165 : FcLB (evalCNF [[4, 11], [10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1164

theorem s_M8_rng_p_1166 : FcLB (evalCNF [[4, 11], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1165

theorem s_M8_rng_p_1167 : FcLB (evalCNF [[4, 11], [10, 11], [10, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1168 : FcLB (evalCNF [[13], [4, 11], [10, 11], [10, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1167

theorem s_M8_rng_p_1169 : FcLB (evalCNF [[4, 11], [10, 11], [10, 17], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1170 : FcLB (evalCNF [[4, 11], [10, 11], [10, 17], [13, 16], [13, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1168 s_M8_rng_p_1169

theorem s_M8_rng_p_1171 : FcLB (evalCNF [[4, 11], [10, 11], [10, 17], [13, 16], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1170

theorem s_M8_rng_p_1172 : FcLB (evalCNF [[4, 11], [10, 17], [13, 16], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1171

theorem s_M8_rng_p_1173 : FcLB (evalCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1172

theorem s_M8_rng_p_1174 : FcLB (evalCNF [[10, 17], [10, 18], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1175 : FcLB (evalCNF [[13], [10, 17], [10, 18], [14, 18]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1174

theorem s_M8_rng_p_1176 : FcLB (evalCNF [[10, 17], [10, 18], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1177 : FcLB (evalCNF [[10, 17], [10, 18], [13, 16], [14, 18], [13, 14, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1175 s_M8_rng_p_1176

theorem s_M8_rng_p_1178 : FcLB (evalCNF [[13, 16], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1179 : FcLB (evalCNF [[10, 17], [14, 18], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1180 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_403

theorem s_M8_rng_p_1181 : FcLB (evalCNF [[17], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1180

theorem s_M8_rng_p_1182 : FcLB (evalCNF [[14], [10, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1040

theorem s_M8_rng_p_1183 : FcLB (evalCNF [[10, 17], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1182

theorem s_M8_rng_p_1184 : FcLB (evalCNF [[13], [10, 17], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1183

theorem s_M8_rng_p_1185 : FcLB (evalCNF [[13], [17], [14, 18]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_480

theorem s_M8_rng_p_1186 : FcLB (evalCNF [[10, 17], [13, 16], [14, 18], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1178 s_M8_rng_p_1179 s_M8_rng_p_1181 s_M8_rng_p_1184 s_M8_rng_p_1185

theorem s_M8_rng_p_1187 : FcLB (evalCNF [[10, 17], [13, 16], [14, 18], [10, 11, 18], [13, 14, 17]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1177 s_M8_rng_p_1186

theorem s_M8_rng_p_1188 : FcLB (evalCNF [[10, 17], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1187

theorem s_M8_rng_p_1189 : FcLB (evalCNF [[13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1188

theorem s_M8_rng_p_1190 : FcLB (evalCNF [[10, 18], [14, 17], [9, 10, 17], [14, 15, 18]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_192 s_M8_rng_p_78

theorem s_M8_rng_p_1191 : FcLB (evalCNF [[10, 18], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1190

theorem s_M8_rng_p_1192 : FcLB (evalCNF [[10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1191

theorem s_M8_rng_p_1193 : FcLB (evalCNF [[4], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1192

theorem s_M8_rng_p_1194 : FcLB (evalCNF [[10, 17], [13, 16], [13, 14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1195 : FcLB (evalCNF [[13], [10, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1019

theorem s_M8_rng_p_1196 : FcLB (evalCNF [[10, 17], [13, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1195

theorem s_M8_rng_p_1197 : FcLB (evalCNF [[14], [10, 17], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1196

theorem s_M8_rng_p_1198 : FcLB (evalCNF [[13], [14, 15]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_735

theorem s_M8_rng_p_1199 : FcLB (evalCNF [[13, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1198

theorem s_M8_rng_p_1200 : FcLB (evalCNF [[17], [13, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1199

theorem s_M8_rng_p_1201 : FcLB (evalCNF [[17], [13, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_402

theorem s_M8_rng_p_1202 : FcLB (evalCNF [[14], [17], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1201

theorem s_M8_rng_p_1203 : FcLB (evalCNF [[10, 17], [13, 16], [14, 15], [13, 14, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1194 s_M8_rng_p_987 s_M8_rng_p_1197 s_M8_rng_p_1200 s_M8_rng_p_1202

theorem s_M8_rng_p_1204 : FcLB (evalCNF [[10, 17], [13, 16], [13, 14, 17], [14, 15, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1203

theorem s_M8_rng_p_1205 : FcLB (evalCNF [[13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1204

theorem s_M8_rng_p_1206 : FcLB (evalCNF [[11], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1205

theorem s_M8_rng_p_1207 : FcLB (evalCNF [[11], [10, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1019

theorem s_M8_rng_p_1208 : FcLB (evalCNF [[4, 11], [10, 17]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1207

theorem s_M8_rng_p_1209 : FcLB (evalCNF [[18], [4, 11], [10, 17]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1208

theorem s_M8_rng_p_1210 : FcLB (evalCNF [[4, 11], [10, 17], [14, 18], [10, 11, 18]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1118 s_M8_rng_p_1131 s_M8_rng_p_1121 s_M8_rng_p_1209 s_M8_rng_p_1125

theorem s_M8_rng_p_1211 : FcLB (evalCNF [[4, 11], [14, 18], [9, 10, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1210

theorem s_M8_rng_p_1212 : FcLB (evalCNF [[4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1211

theorem s_M8_rng_p_1213 : FcLB (evalCNF [[13], [4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1212

theorem s_M8_rng_p_1214 : FcLB (evalCNF [[4, 11], [10, 17], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1188

theorem s_M8_rng_p_1215 : FcLB (evalCNF [[4, 11], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1045

theorem s_M8_rng_p_1216 : FcLB (evalCNF [[13, 16], [14, 18], [9, 10, 17], [13, 14, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1113

theorem s_M8_rng_p_1217 : FcLB (evalCNF [[13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1216

set_option maxHeartbeats 4000000 in
theorem s_M8_rng_p_1218 : FcLB (evalCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 13 :=
  have hn : isNormCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_4 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 4 false = [[11], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_4 : isNormCNF [[11], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_4 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 4 true = [[13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_4 : isNormCNF [[13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_9 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 9 false = [[4, 11], [10, 17], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_9 : isNormCNF [[4, 11], [10, 17], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_9 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 9 true = [[4, 11], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_9 : isNormCNF [[4, 11], [13, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_10 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 10 false = [[4, 11], [9, 17], [11, 18], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_10 : isNormCNF [[4, 11], [9, 17], [11, 18], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_10 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 10 true = [[4, 11], [13, 16], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_10 : isNormCNF [[4, 11], [13, 16], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_11 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 11 false = [[4], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn0_11 : isNormCNF [[4], [10, 18], [13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr1_11 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 11 true = [[13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] := rfl
  have hn1_11 : isNormCNF [[13, 16], [9, 10, 17], [13, 14, 17], [14, 15, 18]] = true := rfl
  have hr0_13 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 13 false = [[16], [4, 11], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_13 : isNormCNF [[16], [4, 11], [14, 17], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_13 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 13 true = [[4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_13 : isNormCNF [[4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_14 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 14 false = [[4, 11], [13, 16], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] := rfl
  have hn0_14 : isNormCNF [[4, 11], [13, 16], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr1_14 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 14 true = [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18]] := rfl
  have hn1_14 : isNormCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18]] = true := rfl
  have hr0_15 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 15 false = [[4, 11], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn0_15 : isNormCNF [[4, 11], [13, 16], [14, 18], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr1_15 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 15 true = [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]] := rfl
  have hn1_15 : isNormCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17]] = true := rfl
  have hr0_16 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 16 false = [[13], [4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_16 : isNormCNF [[13], [4, 11], [9, 10, 17], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_16 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 16 true = [[4, 11], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] := rfl
  have hr0_17 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 17 false = [[4, 11], [9, 10], [13, 14], [13, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn0_17 : isNormCNF [[4, 11], [9, 10], [13, 14], [13, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr1_17 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 17 true = [[4, 11], [13, 16], [10, 11, 18], [14, 15, 18]] := rfl
  have hn1_17 : isNormCNF [[4, 11], [13, 16], [10, 11, 18], [14, 15, 18]] = true := rfl
  have hr0_18 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 18 false = [[4, 11], [10, 11], [13, 16], [14, 15], [9, 10, 17], [13, 14, 17]] := rfl
  have hn0_18 : isNormCNF [[4, 11], [10, 11], [13, 16], [14, 15], [9, 10, 17], [13, 14, 17]] = true := rfl
  have hr1_18 : restrictCNF [[4, 11], [13, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]] 18 true = [[4, 11], [13, 16], [9, 10, 17], [13, 14, 17]] := rfl
  have hn1_18 : isNormCNF [[4, 11], [13, 16], [9, 10, 17], [13, 14, 17]] = true := rfl
  cnf_first_gate (vs := [4, 9, 10, 11, 13, 14, 15, 16, 17, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km6 hn hn0_4 hr0_4 hr1_11 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1217 rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189) (fg_km1_d1 hn hr1_4 rfl (le_of_ble rfl) s_M8_rng_p_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km1_d2 hn hn1_13 hr0_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189) (fg_km1_d2 hn hn1_13 hr1_4 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km1_d2 hn hn1_15 hr0_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km1_d2 hn hn0_15 hr1_4 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189) (fg_km1_d2 hn hn1_15 hr1_4 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_4 hr0_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn1_4 hr1_4 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km2_d2 hn hn1_4 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1206) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1189)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km4 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d1 hn hr0_9 rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km4 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1214) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1160)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km4 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km6 hn hn1_11 hr1_11 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1148 rfl (le_of_ble rfl) s_M8_rng_p_1153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km4 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1193) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km4 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km5 hn hn0_16 hr1_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1148 rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km2_d1 hn hr1_16 rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km4 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1153) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km3 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1143) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_M8_rng_p_1215) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1213) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1166)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1109) (fg_km3 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_M8_rng_p_1130)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1219 : FcLB (evalCNF [[4, 11], [13, 16], [8, 9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 15 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1094 s_M8_rng_p_1218

theorem s_M8_rng_p_1220 : FcLB (evalCNF [[4, 11], [13, 16], [0, 8, 15], [8, 9, 16], [9, 10, 17], [10, 11, 18], [13, 14, 17], [14, 15, 18]]) 17 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_M8_rng_p_1012 s_M8_rng_p_1219

theorem s_M8_rng_p_1221 : FcLB (evalCNF [[4, 11], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [13, 14, 17], [14, 15, 18], [2, 9, 10, 17]]) 18 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1220

theorem s_M8_rng_p_1222 : FcLB (evalCNF [[4, 11], [13, 16], [0, 8, 15], [8, 9, 16], [10, 11, 18], [14, 15, 18], [2, 9, 10, 17], [6, 13, 14, 17]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1221

theorem s_M8_rng_p_1223 : FcLB (evalCNF [[10, 11], [10, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1224 : FcLB (evalCNF [[10, 11], [11, 12], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1225 : FcLB (evalCNF [[10, 17], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1226 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1227 : FcLB (evalCNF [[11, 12], [12, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1228 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_432

theorem s_M8_rng_p_1229 : FcLB (evalCNF [[12], [10, 11]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1228

theorem s_M8_rng_p_1230 : FcLB (evalCNF [[12], [17], [10, 11]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1229

theorem s_M8_rng_p_1231 : FcLB (evalCNF [[10], [13], [11, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_434

theorem s_M8_rng_p_1232 : FcLB (evalCNF [[10], [12], [13, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_344

theorem s_M8_rng_p_1233 : FcLB (evalCNF [[11], [13], [10, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1195

theorem s_M8_rng_p_1234 : FcLB (evalCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]]) 7 :=
  have hn : isNormCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 false = [[11], [17], [12, 13]] := rfl
  have hn0_10 : isNormCNF [[11], [17], [12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 10 true = [[11, 12], [12, 13], [13, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 13], [13, 17]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 false = [[10], [12], [13, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12], [13, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 11 true = [[10, 17], [12, 13], [13, 17]] := rfl
  have hn1_11 : isNormCNF [[10, 17], [12, 13], [13, 17]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 false = [[11], [13], [10, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [13], [10, 17]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 12 true = [[10, 11], [10, 17], [13, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [10, 17], [13, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 false = [[12], [17], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [17], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 13 true = [[10, 11], [10, 17], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 17], [11, 12]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 false = [[10], [13], [11, 12]] := rfl
  have hn0_17 : isNormCNF [[10], [13], [11, 12]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 17], [11, 12], [12, 13], [13, 17]] 17 true = [[10, 11], [11, 12], [12, 13]] := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1233 rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1230 rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1227) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1232 rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1225) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1230 rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1223) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1231 rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1226) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_M8_rng_p_1224)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_M8_rng_p_1235 : FcLB (evalCNF [[10, 17], [11, 12], [12, 13], [13, 17], [10, 11, 18]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1234

theorem s_M8_rng_p_1236 : FcLB (evalCNF [[11, 12], [12, 13], [13, 17], [9, 10, 17], [10, 11, 18]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1235

theorem s_M8_rng_p_1237 : FcLB (evalCNF [[11, 12], [13, 17], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1236

theorem s_M8_rng_p_1238 : FcLB (evalCNF [[11, 12], [13, 17], [15, 18], [9, 10, 17], [10, 11, 18], [12, 13, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1237

theorem s_M8_rng_p_1239 : FcLB (evalCNF [[8, 16], [11, 12], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1240 : FcLB (evalCNF [[11, 12], [13, 17], [12, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_M8_rng_p_1241 : FcLB (evalCNF [[12], [8, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_754

theorem s_M8_rng_p_1242 : FcLB (evalCNF [[8, 16], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1241

theorem s_M8_rng_p_1243 : FcLB (evalCNF [[13], [8, 16], [11, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1242

theorem s_M8_rng_p_1244 : FcLB (evalCNF [[11, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_357

theorem s_M8_rng_p_1245 : FcLB (evalCNF [[16], [11, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1244

theorem s_M8_rng_p_1246 : FcLB (evalCNF [[13], [16], [11, 12]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_419

theorem s_M8_rng_p_1247 : FcLB (evalCNF [[8, 16], [11, 12], [13, 17], [12, 13, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_M8_rng_p_1239 s_M8_rng_p_1240 s_M8_rng_p_1243 s_M8_rng_p_1245 s_M8_rng_p_1246

theorem s_M8_rng_p_1248 : FcLB (evalCNF [[15], [8, 16], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1247

theorem s_M8_rng_p_1249 : FcLB (evalCNF [[8, 15], [8, 16], [11, 12], [13, 17], [12, 13, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_M8_rng_p_1247

end FcKernel.Certs
