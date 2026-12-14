import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_spk_p_c0
import FcKernel.Certs.Grid3x3_spk_p_c1
import FcKernel.Certs.Grid3x3_spk_p_c2
import FcKernel.Certs.Grid3x3_spk_p_c3

namespace FcKernel.Certs

theorem s_Grid3x3_spk_p_1000 : FcLB (evalCNF [[8, 19], [9, 10], [12, 15], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_999

theorem s_Grid3x3_spk_p_1001 : FcLB (evalCNF [[8, 19], [9, 10], [11, 12], [12, 15], [6, 14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_953 s_Grid3x3_spk_p_1000

theorem s_Grid3x3_spk_p_1002 : FcLB (evalCNF [[8, 19], [9, 10], [11, 12], [12, 15], [6, 14, 18], [10, 13, 14], [16, 18, 19], [4, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1001

theorem s_Grid3x3_spk_p_1003 : FcLB (evalCNF [[8, 19], [9, 10], [11, 12], [12, 15], [6, 14, 18], [10, 13, 14], [4, 13, 15, 16], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1002

theorem s_Grid3x3_spk_p_1004 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1005 : FcLB (evalCNF [[15], [13, 14], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1004

theorem s_Grid3x3_spk_p_1006 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [16, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1005 s_Grid3x3_spk_p_600

theorem s_Grid3x3_spk_p_1007 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1006

theorem s_Grid3x3_spk_p_1008 : FcLB (evalCNF [[11, 12], [13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1007

theorem s_Grid3x3_spk_p_1009 : FcLB (evalCNF [[12, 15], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1005 s_Grid3x3_spk_p_600

theorem s_Grid3x3_spk_p_1010 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1009

theorem s_Grid3x3_spk_p_1011 : FcLB (evalCNF [[8, 17], [13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1010

theorem s_Grid3x3_spk_p_1012 : FcLB (evalCNF [[12], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_600

theorem s_Grid3x3_spk_p_1013 : FcLB (evalCNF [[11, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1012

theorem s_Grid3x3_spk_p_1014 : FcLB (evalCNF [[17], [11, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1013

theorem s_Grid3x3_spk_p_1015 : FcLB (evalCNF [[17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_600

theorem s_Grid3x3_spk_p_1016 : FcLB (evalCNF [[8, 17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1015

theorem s_Grid3x3_spk_p_1017 : FcLB (evalCNF [[12], [8, 17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1016

theorem s_Grid3x3_spk_p_1018 : FcLB (evalCNF [[12], [17], [13, 14], [14, 18], [16, 18], [13, 15, 16]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1012

theorem s_Grid3x3_spk_p_1019 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1008 s_Grid3x3_spk_p_1011 s_Grid3x3_spk_p_1014 s_Grid3x3_spk_p_1017 s_Grid3x3_spk_p_1018

theorem s_Grid3x3_spk_p_1020 : FcLB (evalCNF [[8, 17], [11, 12], [14, 18], [15, 16], [16, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_658 s_Grid3x3_spk_p_659

theorem s_Grid3x3_spk_p_1021 : FcLB (evalCNF [[8, 17], [11, 12], [14, 18], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1020

theorem s_Grid3x3_spk_p_1022 : FcLB (evalCNF [[8, 17], [11, 12], [14, 18], [16, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 13 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1019 s_Grid3x3_spk_p_1021

theorem s_Grid3x3_spk_p_1023 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [14, 18], [16, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 14 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1022

theorem s_Grid3x3_spk_p_1024 : FcLB (evalCNF [[11, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_144

theorem s_Grid3x3_spk_p_1025 : FcLB (evalCNF [[17], [11, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1024

theorem s_Grid3x3_spk_p_1026 : FcLB (evalCNF [[8, 17], [11, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_663 s_Grid3x3_spk_p_743 s_Grid3x3_spk_p_1025 s_Grid3x3_spk_p_749 s_Grid3x3_spk_p_750

theorem s_Grid3x3_spk_p_1027 : FcLB (evalCNF [[10], [8, 17], [11, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1026

theorem s_Grid3x3_spk_p_1028 : FcLB (evalCNF [[8, 17], [10, 13], [11, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1026

theorem s_Grid3x3_spk_p_1029 : FcLB (evalCNF [[8, 17], [9, 10], [10, 13], [11, 12], [13, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1027 s_Grid3x3_spk_p_1028

theorem s_Grid3x3_spk_p_1030 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [13, 15], [10, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1029

theorem s_Grid3x3_spk_p_1031 : FcLB (evalCNF [[14], [8, 17], [11, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1026

theorem s_Grid3x3_spk_p_1032 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1026

theorem s_Grid3x3_spk_p_1033 : FcLB (evalCNF [[8, 17], [11, 12], [13, 14], [13, 15], [14, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1031 s_Grid3x3_spk_p_1032

theorem s_Grid3x3_spk_p_1034 : FcLB (evalCNF [[8, 17], [11, 12], [13, 15], [14, 18], [10, 13, 14], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1033

theorem s_Grid3x3_spk_p_1035 : FcLB (evalCNF [[8, 17], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1036 : FcLB (evalCNF [[8, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_460

theorem s_Grid3x3_spk_p_1037 : FcLB (evalCNF [[15], [8, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1036

theorem s_Grid3x3_spk_p_1038 : FcLB (evalCNF [[17], [13, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_37

theorem s_Grid3x3_spk_p_1039 : FcLB (evalCNF [[8, 17], [13, 15]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1038

theorem s_Grid3x3_spk_p_1040 : FcLB (evalCNF [[12], [8, 17], [13, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1039

theorem s_Grid3x3_spk_p_1041 : FcLB (evalCNF [[12], [15], [8, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_790

theorem s_Grid3x3_spk_p_1042 : FcLB (evalCNF [[8, 17], [11, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_647 s_Grid3x3_spk_p_1035 s_Grid3x3_spk_p_1037 s_Grid3x3_spk_p_1040 s_Grid3x3_spk_p_1041

theorem s_Grid3x3_spk_p_1043 : FcLB (evalCNF [[10], [8, 17], [11, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1042

theorem s_Grid3x3_spk_p_1044 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [13, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1043

theorem s_Grid3x3_spk_p_1045 : FcLB (evalCNF [[14], [8, 17], [9, 10], [11, 12], [13, 15], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1044

theorem s_Grid3x3_spk_p_1046 : FcLB (evalCNF [[18], [8, 17], [11, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1042

theorem s_Grid3x3_spk_p_1047 : FcLB (evalCNF [[8, 17], [11, 12], [13, 15], [14, 18], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1046

theorem s_Grid3x3_spk_p_1048 : FcLB (evalCNF [[10], [8, 17], [11, 12], [13, 15], [14, 18], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1047

theorem s_Grid3x3_spk_p_1049 : FcLB (evalCNF [[8, 17], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1050 : FcLB (evalCNF [[8, 17], [13, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_655

theorem s_Grid3x3_spk_p_1051 : FcLB (evalCNF [[12], [8, 17], [13, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1050

theorem s_Grid3x3_spk_p_1052 : FcLB (evalCNF [[8, 17], [11, 12], [13, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1049 s_Grid3x3_spk_p_137 s_Grid3x3_spk_p_1051 s_Grid3x3_spk_p_302 s_Grid3x3_spk_p_304

theorem s_Grid3x3_spk_p_1053 : FcLB (evalCNF [[10], [8, 17], [11, 12], [13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1052

theorem s_Grid3x3_spk_p_1054 : FcLB (evalCNF [[10], [14], [8, 17], [11, 12], [13, 15], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1053

theorem s_Grid3x3_spk_p_1055 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [13, 15], [14, 18], [10, 13, 14], [12, 15, 17]]) 13 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1030 s_Grid3x3_spk_p_1034 s_Grid3x3_spk_p_1045 s_Grid3x3_spk_p_1048 s_Grid3x3_spk_p_1054

theorem s_Grid3x3_spk_p_1056 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [14, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 14 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1055

theorem s_Grid3x3_spk_p_1057 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [14, 18], [7, 16, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]]) 16 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1023 s_Grid3x3_spk_p_1056

theorem s_Grid3x3_spk_p_1058 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [14, 18], [7, 16, 18], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1057

theorem s_Grid3x3_spk_p_1059 : FcLB (evalCNF [[8, 17], [9, 10], [11, 12], [6, 14, 18], [7, 16, 18], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1058

theorem s_Grid3x3_spk_p_1060 : FcLB (evalCNF [[6, 14], [9, 10], [13, 16], [16, 19], [17, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_839 s_Grid3x3_spk_p_840

theorem s_Grid3x3_spk_p_1061 : FcLB (evalCNF [[6, 14], [9, 10], [16, 19], [17, 19], [4, 13, 16], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1060

theorem s_Grid3x3_spk_p_1062 : FcLB (evalCNF [[4, 13], [9, 10], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1063 : FcLB (evalCNF [[4]]) 0 :=
  cnf_triv [[4]]

theorem s_Grid3x3_spk_p_1064 : FcLB (evalCNF [[4, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1063

theorem s_Grid3x3_spk_p_1065 : FcLB (evalCNF [[10], [4, 13]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1064

theorem s_Grid3x3_spk_p_1066 : FcLB (evalCNF [[4, 13], [9, 10]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1065

theorem s_Grid3x3_spk_p_1067 : FcLB (evalCNF [[14], [4, 13], [9, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1066

theorem s_Grid3x3_spk_p_1068 : FcLB (evalCNF [[4, 13], [9, 10], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_843 s_Grid3x3_spk_p_1062 s_Grid3x3_spk_p_846 s_Grid3x3_spk_p_1067 s_Grid3x3_spk_p_850

theorem s_Grid3x3_spk_p_1069 : FcLB (evalCNF [[19], [4, 13], [9, 10], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1068

theorem s_Grid3x3_spk_p_1070 : FcLB (evalCNF [[4, 13], [9, 10], [14, 18], [18, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1068

theorem s_Grid3x3_spk_p_1071 : FcLB (evalCNF [[4, 13], [9, 10], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1069 s_Grid3x3_spk_p_1070

theorem s_Grid3x3_spk_p_1072 : FcLB (evalCNF [[4, 13], [9, 10], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1071

theorem s_Grid3x3_spk_p_1073 : FcLB (evalCNF [[4, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1074 : FcLB (evalCNF [[4, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1063

theorem s_Grid3x3_spk_p_1075 : FcLB (evalCNF [[19], [4, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1074

theorem s_Grid3x3_spk_p_1076 : FcLB (evalCNF [[4, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1075

theorem s_Grid3x3_spk_p_1077 : FcLB (evalCNF [[18], [4, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1076

theorem s_Grid3x3_spk_p_1078 : FcLB (evalCNF [[4, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_221 s_Grid3x3_spk_p_1073 s_Grid3x3_spk_p_224 s_Grid3x3_spk_p_1077 s_Grid3x3_spk_p_228

theorem s_Grid3x3_spk_p_1079 : FcLB (evalCNF [[10], [4, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1078

theorem s_Grid3x3_spk_p_1080 : FcLB (evalCNF [[4, 16], [10, 14], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1078

theorem s_Grid3x3_spk_p_1081 : FcLB (evalCNF [[4, 16], [9, 10], [10, 14], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1079 s_Grid3x3_spk_p_1080

theorem s_Grid3x3_spk_p_1082 : FcLB (evalCNF [[4, 16], [9, 10], [10, 14], [17, 19], [6, 14, 18], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1081

theorem s_Grid3x3_spk_p_1083 : FcLB (evalCNF [[13, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1084 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_64

theorem s_Grid3x3_spk_p_1085 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1084

theorem s_Grid3x3_spk_p_1086 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_874

theorem s_Grid3x3_spk_p_1087 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1086

theorem s_Grid3x3_spk_p_1088 : FcLB (evalCNF [[16], [18], [17, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_54

theorem s_Grid3x3_spk_p_1089 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1083 s_Grid3x3_spk_p_721 s_Grid3x3_spk_p_1085 s_Grid3x3_spk_p_1087 s_Grid3x3_spk_p_1088

theorem s_Grid3x3_spk_p_1090 : FcLB (evalCNF [[10], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1089

theorem s_Grid3x3_spk_p_1091 : FcLB (evalCNF [[6, 18], [10, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1089

theorem s_Grid3x3_spk_p_1092 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1090 s_Grid3x3_spk_p_1091

theorem s_Grid3x3_spk_p_1093 : FcLB (evalCNF [[6, 18], [9, 10], [10, 13], [17, 19], [4, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1092

theorem s_Grid3x3_spk_p_1094 : FcLB (evalCNF [[4, 16]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_62

theorem s_Grid3x3_spk_p_1095 : FcLB (evalCNF [[19], [4, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1094

theorem s_Grid3x3_spk_p_1096 : FcLB (evalCNF [[4, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1095

theorem s_Grid3x3_spk_p_1097 : FcLB (evalCNF [[18], [4, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1096

theorem s_Grid3x3_spk_p_1098 : FcLB (evalCNF [[4, 16], [6, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1073 s_Grid3x3_spk_p_721 s_Grid3x3_spk_p_1097 s_Grid3x3_spk_p_1087 s_Grid3x3_spk_p_1088

theorem s_Grid3x3_spk_p_1099 : FcLB (evalCNF [[4, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1098

theorem s_Grid3x3_spk_p_1100 : FcLB (evalCNF [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1099

theorem s_Grid3x3_spk_p_1101 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [4, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1102 : FcLB (evalCNF [[13, 14], [16, 18], [4, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1103 : FcLB (evalCNF [[13, 14], [16, 18], [4, 13, 16], [6, 14, 18]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1101 s_Grid3x3_spk_p_1102

theorem s_Grid3x3_spk_p_1104 : FcLB (evalCNF [[13, 14], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1103

theorem s_Grid3x3_spk_p_1105 : FcLB (evalCNF [[13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1104

theorem s_Grid3x3_spk_p_1106 : FcLB (evalCNF [[9], [13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1105

theorem s_Grid3x3_spk_p_1107 : FcLB (evalCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588

theorem s_Grid3x3_spk_p_1108 : FcLB (evalCNF [[13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_85

theorem s_Grid3x3_spk_p_1109 : FcLB (evalCNF [[17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1108

theorem s_Grid3x3_spk_p_1110 : FcLB (evalCNF [[13, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1111 : FcLB (evalCNF [[10], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1110

theorem s_Grid3x3_spk_p_1112 : FcLB (evalCNF [[10, 13], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1113 : FcLB (evalCNF [[9, 10], [10, 13], [13, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1111 s_Grid3x3_spk_p_1112

theorem s_Grid3x3_spk_p_1114 : FcLB (evalCNF [[9, 10], [13, 16], [16, 19], [17, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1113

theorem s_Grid3x3_spk_p_1115 : FcLB (evalCNF [[9, 10], [13, 16], [17, 19], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1114

theorem s_Grid3x3_spk_p_1116 : FcLB (evalCNF [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1115

theorem s_Grid3x3_spk_p_1117 : FcLB (evalCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_914

theorem s_Grid3x3_spk_p_1118 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [4, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1119 : FcLB (evalCNF [[13, 14], [16, 18], [4, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1120 : FcLB (evalCNF [[13, 14], [16, 18], [4, 13, 16], [6, 14, 18]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1118 s_Grid3x3_spk_p_1119

theorem s_Grid3x3_spk_p_1121 : FcLB (evalCNF [[16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1120

theorem s_Grid3x3_spk_p_1122 : FcLB (evalCNF [[9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1121

theorem s_Grid3x3_spk_p_1123 : FcLB (evalCNF [[17], [9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1122

theorem s_Grid3x3_spk_p_1124 : FcLB (evalCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_931

theorem s_Grid3x3_spk_p_1125 : FcLB (evalCNF [[19], [9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1124

theorem s_Grid3x3_spk_p_1126 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_934

theorem s_Grid3x3_spk_p_1127 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1126

theorem s_Grid3x3_spk_p_1128 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_221 s_Grid3x3_spk_p_1083 s_Grid3x3_spk_p_224 s_Grid3x3_spk_p_1127 s_Grid3x3_spk_p_228

theorem s_Grid3x3_spk_p_1129 : FcLB (evalCNF [[14, 18], [17, 19], [4, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1128

theorem s_Grid3x3_spk_p_1130 : FcLB (evalCNF [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1129

theorem s_Grid3x3_spk_p_1131 : FcLB (evalCNF [[10], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1130

theorem s_Grid3x3_spk_p_1132 : FcLB (evalCNF [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_914

theorem s_Grid3x3_spk_p_1133 : FcLB (evalCNF [[14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_67

theorem s_Grid3x3_spk_p_1134 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1133

theorem s_Grid3x3_spk_p_1135 : FcLB (evalCNF [[9, 10], [14, 18], [4, 13, 16], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1068

theorem s_Grid3x3_spk_p_1136 : FcLB (evalCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1135

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_1137 : FcLB (evalCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_4 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 4 false = [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_4 : isNormCNF [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_4 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 4 true = [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_4 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 6 false = [[9, 10], [14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[9, 10], [14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 6 true = [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 9 false = [[10], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 9 true = [[17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 10 false = [[9], [13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 10 true = [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 13 false = [[4, 16], [9, 10], [10, 14], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[4, 16], [9, 10], [10, 14], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 13 true = [[9, 10], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 14 false = [[6, 18], [9, 10], [10, 13], [17, 19], [4, 13, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[6, 18], [9, 10], [10, 13], [17, 19], [4, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 14 true = [[9, 10], [17, 19], [4, 13, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 16 false = [[4, 13], [9, 10], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[4, 13], [9, 10], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 16 true = [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 17 false = [[19], [9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[19], [9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 17 true = [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 18 false = [[6, 14], [9, 10], [16, 19], [17, 19], [4, 13, 16], [10, 13, 14]] := rfl
  have hn0_18 : isNormCNF [[6, 14], [9, 10], [16, 19], [17, 19], [4, 13, 16], [10, 13, 14]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 18 true = [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 19 false = [[17], [9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 19 true = [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] = true := rfl
  cnf_first_gate (vs := [4, 6, 9, 10, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_14 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_16 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km4 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn1_17 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_17 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km1_d2 hn hn1_17 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_18 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn1_19 hr0_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1132) (fg_km1_d2 hn hn0_19 hr1_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107) (fg_km1_d2 hn hn1_19 hr1_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1107)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn0_6 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn1_6 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1134) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1116)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1100 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1131) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1109)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km5 hn hn1_19 hr1_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1100 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1106)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1072)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1125) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1136 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1123) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1061)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1138 : FcLB (evalCNF [[12], [9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1137

theorem s_Grid3x3_spk_p_1139 : FcLB (evalCNF [[4, 13], [14, 18], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1140 : FcLB (evalCNF [[4, 13], [9, 10], [10, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1141 : FcLB (evalCNF [[4, 13], [14, 18]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_274

theorem s_Grid3x3_spk_p_1142 : FcLB (evalCNF [[10], [4, 13], [14, 18]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1141

theorem s_Grid3x3_spk_p_1143 : FcLB (evalCNF [[4, 13], [9, 10]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_279

theorem s_Grid3x3_spk_p_1144 : FcLB (evalCNF [[14], [4, 13], [9, 10]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1143

theorem s_Grid3x3_spk_p_1145 : FcLB (evalCNF [[4, 13]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_36

theorem s_Grid3x3_spk_p_1146 : FcLB (evalCNF [[14], [4, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1145

theorem s_Grid3x3_spk_p_1147 : FcLB (evalCNF [[10], [14], [4, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1146

theorem s_Grid3x3_spk_p_1148 : FcLB (evalCNF [[4, 13], [9, 10], [14, 18], [10, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1139 s_Grid3x3_spk_p_1140 s_Grid3x3_spk_p_1142 s_Grid3x3_spk_p_1144 s_Grid3x3_spk_p_1147

theorem s_Grid3x3_spk_p_1149 : FcLB (evalCNF [[19], [4, 13], [9, 10], [14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1148

theorem s_Grid3x3_spk_p_1150 : FcLB (evalCNF [[4, 13], [9, 10], [14, 18], [18, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1148

theorem s_Grid3x3_spk_p_1151 : FcLB (evalCNF [[4, 13], [9, 10], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1149 s_Grid3x3_spk_p_1150

theorem s_Grid3x3_spk_p_1152 : FcLB (evalCNF [[4, 13], [9, 10], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1151

theorem s_Grid3x3_spk_p_1153 : FcLB (evalCNF [[6, 14], [9, 10], [13, 16], [16, 19], [17, 19], [10, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_963 s_Grid3x3_spk_p_964

theorem s_Grid3x3_spk_p_1154 : FcLB (evalCNF [[6, 14], [9, 10], [16, 19], [17, 19], [4, 13, 16], [10, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1153

theorem s_Grid3x3_spk_p_1155 : FcLB (evalCNF [[4, 16], [6, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_721 s_Grid3x3_spk_p_1073 s_Grid3x3_spk_p_723 s_Grid3x3_spk_p_1077 s_Grid3x3_spk_p_228

theorem s_Grid3x3_spk_p_1156 : FcLB (evalCNF [[6, 18], [17, 19], [4, 13, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1155

theorem s_Grid3x3_spk_p_1157 : FcLB (evalCNF [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1156

theorem s_Grid3x3_spk_p_1158 : FcLB (evalCNF [[13, 14], [16, 18], [4, 13, 16], [6, 14, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_981 s_Grid3x3_spk_p_982

theorem s_Grid3x3_spk_p_1159 : FcLB (evalCNF [[13, 14], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1158

theorem s_Grid3x3_spk_p_1160 : FcLB (evalCNF [[13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1159

theorem s_Grid3x3_spk_p_1161 : FcLB (evalCNF [[9], [13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1160

theorem s_Grid3x3_spk_p_1162 : FcLB (evalCNF [[9, 10], [10, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1163 : FcLB (evalCNF [[19], [9, 10], [10, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1162

theorem s_Grid3x3_spk_p_1164 : FcLB (evalCNF [[9, 10], [10, 13], [13, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1165 : FcLB (evalCNF [[9, 10], [10, 13], [13, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1163 s_Grid3x3_spk_p_1164

theorem s_Grid3x3_spk_p_1166 : FcLB (evalCNF [[9, 10], [10, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1165

theorem s_Grid3x3_spk_p_1167 : FcLB (evalCNF [[9, 10], [13, 16], [17, 19], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1166

theorem s_Grid3x3_spk_p_1168 : FcLB (evalCNF [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1167

theorem s_Grid3x3_spk_p_1169 : FcLB (evalCNF [[17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1133

theorem s_Grid3x3_spk_p_1170 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [18, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_265

theorem s_Grid3x3_spk_p_1171 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1170

theorem s_Grid3x3_spk_p_1172 : FcLB (evalCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1171

theorem s_Grid3x3_spk_p_1173 : FcLB (evalCNF [[9, 10], [14, 18], [4, 13, 16], [10, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_211

theorem s_Grid3x3_spk_p_1174 : FcLB (evalCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1173

theorem s_Grid3x3_spk_p_1175 : FcLB (evalCNF [[13, 14], [16, 18], [4, 13, 16], [6, 14, 18]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_973 s_Grid3x3_spk_p_974

theorem s_Grid3x3_spk_p_1176 : FcLB (evalCNF [[16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1175

theorem s_Grid3x3_spk_p_1177 : FcLB (evalCNF [[9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1176

theorem s_Grid3x3_spk_p_1178 : FcLB (evalCNF [[17], [9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1177

theorem s_Grid3x3_spk_p_1179 : FcLB (evalCNF [[19], [9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1136

theorem s_Grid3x3_spk_p_1180 : FcLB (evalCNF [[19], [14, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_58

theorem s_Grid3x3_spk_p_1181 : FcLB (evalCNF [[14, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1180

theorem s_Grid3x3_spk_p_1182 : FcLB (evalCNF [[16], [14, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1181

theorem s_Grid3x3_spk_p_1183 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1083 s_Grid3x3_spk_p_221 s_Grid3x3_spk_p_1085 s_Grid3x3_spk_p_1182 s_Grid3x3_spk_p_1088

theorem s_Grid3x3_spk_p_1184 : FcLB (evalCNF [[13, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1183

theorem s_Grid3x3_spk_p_1185 : FcLB (evalCNF [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1184

theorem s_Grid3x3_spk_p_1186 : FcLB (evalCNF [[10], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1185

theorem s_Grid3x3_spk_p_1187 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1173

theorem s_Grid3x3_spk_p_1188 : FcLB (evalCNF [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1108

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_1189 : FcLB (evalCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_4 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 4 false = [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_4 : isNormCNF [[9, 10], [13, 16], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_4 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 4 true = [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_4 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_6 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 6 false = [[9, 10], [14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[9, 10], [14, 18], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 6 true = [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 9 false = [[10], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 9 true = [[17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 10 false = [[9], [13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [13, 14], [17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 10 true = [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[17, 19], [4, 13, 16], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 13 false = [[4, 16], [9, 10], [10, 14], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[4, 16], [9, 10], [10, 14], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 13 true = [[9, 10], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 14 false = [[6, 18], [9, 10], [10, 13], [17, 19], [4, 13, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[6, 18], [9, 10], [10, 13], [17, 19], [4, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 14 true = [[9, 10], [17, 19], [4, 13, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 16 false = [[4, 13], [9, 10], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[4, 13], [9, 10], [17, 19], [18, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 16 true = [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [17, 19], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 17 false = [[19], [9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[19], [9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 17 true = [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 18 false = [[6, 14], [9, 10], [16, 19], [17, 19], [4, 13, 16], [10, 13, 14]] := rfl
  have hn0_18 : isNormCNF [[6, 14], [9, 10], [16, 19], [17, 19], [4, 13, 16], [10, 13, 14]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 18 true = [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [17, 19], [4, 13, 16], [10, 13, 14]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 19 false = [[17], [9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [9, 10], [16, 18], [4, 13, 16], [6, 14, 18], [10, 13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]] 19 true = [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [4, 13, 16], [6, 14, 18], [10, 13, 14]] = true := rfl
  cnf_first_gate (vs := [4, 6, 9, 10, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km2_d2 hn hn1_4 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_14 hr0_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_14 hr1_4 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km4 hn hn1_4 hr1_4 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn0_4 hr0_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174) (fg_km2_d2 hn hn1_4 hr1_4 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn1_4 hr1_4 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_18 hr0_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km2_d2 hn hn1_4 hr1_4 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_18 hr1_4 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn1_19 hr0_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1188) (fg_km1_d2 hn hn0_19 hr1_4 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172) (fg_km1_d2 hn hn1_19 hr1_4 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1172)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn1_17 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km1_d2 hn hn1_17 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_18 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1187) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1168)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km6 hn hn0_9 hr0_9 hr1_10 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1157 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1186) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1169)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km4 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km4 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km5 hn hn1_19 hr1_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1157 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1161)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km4 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1082)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km3 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km3 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1093)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km3 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1152)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1179) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1174)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1178) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1154)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_1190 : FcLB (evalCNF [[9, 10], [12, 17], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 14 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1189

theorem s_Grid3x3_spk_p_1191 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [16, 18, 19]]) 16 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1138 s_Grid3x3_spk_p_1190

theorem s_Grid3x3_spk_p_1192 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [17, 19], [4, 13, 16], [6, 14, 18], [10, 13, 14], [7, 16, 18, 19]]) 17 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1191

theorem s_Grid3x3_spk_p_1193 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [4, 13, 16], [6, 14, 18], [8, 17, 19], [10, 13, 14], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1192

theorem s_Grid3x3_spk_p_1194 : FcLB (evalCNF [[4, 15], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1195 : FcLB (evalCNF [[4, 15], [11, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1196 : FcLB (evalCNF [[4, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_295

theorem s_Grid3x3_spk_p_1197 : FcLB (evalCNF [[12], [4, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1196

theorem s_Grid3x3_spk_p_1198 : FcLB (evalCNF [[4, 15], [11, 12]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_300

theorem s_Grid3x3_spk_p_1199 : FcLB (evalCNF [[17], [4, 15], [11, 12]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1198

theorem s_Grid3x3_spk_p_1200 : FcLB (evalCNF [[4, 15]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_103

theorem s_Grid3x3_spk_p_1201 : FcLB (evalCNF [[17], [4, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1200

theorem s_Grid3x3_spk_p_1202 : FcLB (evalCNF [[12], [17], [4, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1201

theorem s_Grid3x3_spk_p_1203 : FcLB (evalCNF [[4, 15], [11, 12], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1194 s_Grid3x3_spk_p_1195 s_Grid3x3_spk_p_1197 s_Grid3x3_spk_p_1199 s_Grid3x3_spk_p_1202

theorem s_Grid3x3_spk_p_1204 : FcLB (evalCNF [[18], [4, 15], [11, 12], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1203

theorem s_Grid3x3_spk_p_1205 : FcLB (evalCNF [[4, 15], [11, 12], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1203

theorem s_Grid3x3_spk_p_1206 : FcLB (evalCNF [[4, 15], [11, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1204 s_Grid3x3_spk_p_1205

theorem s_Grid3x3_spk_p_1207 : FcLB (evalCNF [[4, 15], [11, 12], [14, 18], [18, 19], [8, 17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1206

theorem s_Grid3x3_spk_p_1208 : FcLB (evalCNF [[8, 17], [11, 12], [14, 18], [15, 16], [16, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_786 s_Grid3x3_spk_p_787

theorem s_Grid3x3_spk_p_1209 : FcLB (evalCNF [[8, 17], [11, 12], [14, 18], [16, 18], [4, 15, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1208

theorem s_Grid3x3_spk_p_1210 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1211 : FcLB (evalCNF [[14, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_191

theorem s_Grid3x3_spk_p_1212 : FcLB (evalCNF [[19], [14, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1211

theorem s_Grid3x3_spk_p_1213 : FcLB (evalCNF [[8, 19], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_695

theorem s_Grid3x3_spk_p_1214 : FcLB (evalCNF [[16], [8, 19], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1213

theorem s_Grid3x3_spk_p_1215 : FcLB (evalCNF [[16], [19], [14, 18]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_182

theorem s_Grid3x3_spk_p_1216 : FcLB (evalCNF [[8, 19], [14, 18], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_1210 s_Grid3x3_spk_p_900 s_Grid3x3_spk_p_1212 s_Grid3x3_spk_p_1214 s_Grid3x3_spk_p_1215

theorem s_Grid3x3_spk_p_1217 : FcLB (evalCNF [[12], [8, 19], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1216

theorem s_Grid3x3_spk_p_1218 : FcLB (evalCNF [[8, 19], [12, 15], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1216

theorem s_Grid3x3_spk_p_1219 : FcLB (evalCNF [[8, 19], [11, 12], [12, 15], [14, 18], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1217 s_Grid3x3_spk_p_1218

theorem s_Grid3x3_spk_p_1220 : FcLB (evalCNF [[8, 19], [11, 12], [12, 15], [14, 18], [4, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1219

theorem s_Grid3x3_spk_p_1221 : FcLB (evalCNF [[4, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1222 : FcLB (evalCNF [[18], [4, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1074

theorem s_Grid3x3_spk_p_1223 : FcLB (evalCNF [[4, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1222

theorem s_Grid3x3_spk_p_1224 : FcLB (evalCNF [[19], [4, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1223

theorem s_Grid3x3_spk_p_1225 : FcLB (evalCNF [[4, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_73 s_Grid3x3_spk_p_1221 s_Grid3x3_spk_p_77 s_Grid3x3_spk_p_1224 s_Grid3x3_spk_p_83

theorem s_Grid3x3_spk_p_1226 : FcLB (evalCNF [[12], [4, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1225

theorem s_Grid3x3_spk_p_1227 : FcLB (evalCNF [[4, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1225

theorem s_Grid3x3_spk_p_1228 : FcLB (evalCNF [[4, 16], [11, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1226 s_Grid3x3_spk_p_1227

theorem s_Grid3x3_spk_p_1229 : FcLB (evalCNF [[4, 16], [11, 12], [12, 17], [14, 18], [8, 17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1228

theorem s_Grid3x3_spk_p_1230 : FcLB (evalCNF [[4, 16], [8, 19], [14, 18], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_900 s_Grid3x3_spk_p_1221 s_Grid3x3_spk_p_902 s_Grid3x3_spk_p_1224 s_Grid3x3_spk_p_83

theorem s_Grid3x3_spk_p_1231 : FcLB (evalCNF [[8, 19], [14, 18], [4, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1230

theorem s_Grid3x3_spk_p_1232 : FcLB (evalCNF [[14, 18], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1231

theorem s_Grid3x3_spk_p_1233 : FcLB (evalCNF [[15, 17], [16, 19], [4, 15, 16], [8, 17, 19]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_804 s_Grid3x3_spk_p_805

theorem s_Grid3x3_spk_p_1234 : FcLB (evalCNF [[15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1233

theorem s_Grid3x3_spk_p_1235 : FcLB (evalCNF [[14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1234

theorem s_Grid3x3_spk_p_1236 : FcLB (evalCNF [[11], [14, 18], [15, 17], [4, 15, 16], [8, 17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1235

theorem s_Grid3x3_spk_p_1237 : FcLB (evalCNF [[11, 12], [12, 15], [15, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1238 : FcLB (evalCNF [[18], [11, 12], [12, 15], [15, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1237

theorem s_Grid3x3_spk_p_1239 : FcLB (evalCNF [[11, 12], [12, 15], [15, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_1240 : FcLB (evalCNF [[11, 12], [12, 15], [14, 18], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_1238 s_Grid3x3_spk_p_1239

theorem s_Grid3x3_spk_p_1241 : FcLB (evalCNF [[11, 12], [12, 15], [14, 18], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1240

theorem s_Grid3x3_spk_p_1242 : FcLB (evalCNF [[11, 12], [14, 18], [15, 16], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1241

theorem s_Grid3x3_spk_p_1243 : FcLB (evalCNF [[11, 12], [14, 18], [4, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1242

theorem s_Grid3x3_spk_p_1244 : FcLB (evalCNF [[14, 18], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_194

theorem s_Grid3x3_spk_p_1245 : FcLB (evalCNF [[14, 18], [4, 15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1244

theorem s_Grid3x3_spk_p_1246 : FcLB (evalCNF [[11, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_314

theorem s_Grid3x3_spk_p_1247 : FcLB (evalCNF [[11, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1246

theorem s_Grid3x3_spk_p_1248 : FcLB (evalCNF [[11, 12], [14, 18], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1247

theorem s_Grid3x3_spk_p_1249 : FcLB (evalCNF [[11, 12], [17, 19], [4, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_108

end FcKernel.Certs
