import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c14
import FcKernel.Certs.K5_p_c15
import FcKernel.Certs.K5_p_c19
import FcKernel.Certs.K5_p_c20
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26
import FcKernel.Certs.K5_p_c27
import FcKernel.Certs.K5_p_c28
import FcKernel.Certs.K5_p_c32
import FcKernel.Certs.K5_p_c36
import FcKernel.Certs.K5_p_c37

namespace FcKernel.Certs

theorem s_K5_p_10000 : FcLB (evalCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_572

theorem s_K5_p_10001 : FcLB (evalCNF [[5, 11], [3, 12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10000

theorem s_K5_p_10002 : FcLB (evalCNF [[5, 11], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10001

theorem s_K5_p_10003 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10002

theorem s_K5_p_10004 : FcLB (evalCNF [[5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10002

theorem s_K5_p_10005 : FcLB (evalCNF [[3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3471

theorem s_K5_p_10006 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10001

theorem s_K5_p_10007 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10006

theorem s_K5_p_10008 : FcLB (evalCNF [[5, 11], [12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10000

theorem s_K5_p_10009 : FcLB (evalCNF [[12, 14], [1, 5, 11], [5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10008

theorem s_K5_p_10010 : FcLB (evalCNF [[12, 14], [1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10009

theorem s_K5_p_10011 : FcLB (evalCNF [[5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9152 s_K5_p_564

theorem s_K5_p_10012 : FcLB (evalCNF [[5, 11], [2, 6, 13], [5, 6, 8], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10011

theorem s_K5_p_10013 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [5, 6, 8], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10012

theorem s_K5_p_10014 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [0, 5, 6, 8], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10013

theorem s_K5_p_10015 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10014

theorem s_K5_p_10016 : FcLB (evalCNF [[1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10015

theorem s_K5_p_10017 : FcLB (evalCNF [[5, 11], [3, 12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_572

theorem s_K5_p_10018 : FcLB (evalCNF [[5, 11], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10017

theorem s_K5_p_10019 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10018

theorem s_K5_p_10020 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10019

theorem s_K5_p_10021 : FcLB (evalCNF [[3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_8055

theorem s_K5_p_10022 : FcLB (evalCNF [[5], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10021

theorem s_K5_p_10023 : FcLB (evalCNF [[12, 14], [5, 6, 8], [6, 12, 13], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1180 s_K5_p_561

theorem s_K5_p_10024 : FcLB (evalCNF [[12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10023

theorem s_K5_p_10025 : FcLB (evalCNF [[3, 12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10024

theorem s_K5_p_10026 : FcLB (evalCNF [[3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10025

theorem s_K5_p_10027 : FcLB (evalCNF [[1], [6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3469

theorem s_K5_p_10028 : FcLB (evalCNF [[1, 5], [3, 12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10025

theorem s_K5_p_10029 : FcLB (evalCNF [[12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10024

theorem s_K5_p_10030 : FcLB (evalCNF [[1, 5], [12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10029

theorem s_K5_p_10031 : FcLB (evalCNF [[6, 13], [8, 13], [5, 6, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_90

theorem s_K5_p_10032 : FcLB (evalCNF [[6, 13], [4, 8, 13], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10031

theorem s_K5_p_10033 : FcLB (evalCNF [[2, 6, 13], [4, 8, 13], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10032

theorem s_K5_p_10034 : FcLB (evalCNF [[1, 5], [2, 6, 13], [4, 8, 13], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10033

theorem s_K5_p_10035 : FcLB (evalCNF [[1, 5], [2, 6, 13], [5, 6, 8], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10034

theorem s_K5_p_10036 : FcLB (evalCNF [[1, 5], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10035

theorem s_K5_p_10037 : FcLB (evalCNF [[3, 12, 14], [5, 6, 8], [6, 12, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10023

theorem s_K5_p_10038 : FcLB (evalCNF [[3, 12, 14], [5, 6, 8], [8, 13, 14], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10037

theorem s_K5_p_10039 : FcLB (evalCNF [[1, 5], [3, 12, 14], [5, 6, 8], [8, 13, 14], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10038

theorem s_K5_p_10040 : FcLB (evalCNF [[1, 5], [5, 6], [3, 12, 14], [4, 13, 14], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9384

theorem s_K5_p_10041 : FcLB (evalCNF [[1, 5], [5, 6], [3, 12, 14], [4, 13, 14], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10040

theorem s_K5_p_10042 : FcLB (evalCNF [[3, 14], [2, 6, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6675

theorem s_K5_p_10043 : FcLB (evalCNF [[5], [3, 14], [2, 6, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10042

theorem s_K5_p_10044 : FcLB (evalCNF [[6, 13], [5, 6, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_10045 : FcLB (evalCNF [[3, 14], [6, 13], [5, 6, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10044

theorem s_K5_p_10046 : FcLB (evalCNF [[3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10045

theorem s_K5_p_10047 : FcLB (evalCNF [[3, 14], [6, 8], [2, 6, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3504

theorem s_K5_p_10048 : FcLB (evalCNF [[1], [3, 14], [6, 8], [2, 6, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10047

theorem s_K5_p_10049 : FcLB (evalCNF [[1, 5], [3, 14], [6, 13], [5, 6, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10045

theorem s_K5_p_10050 : FcLB (evalCNF [[1, 5], [3, 14], [5, 6, 8], [8, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10051 : FcLB (evalCNF [[2, 6], [8, 14], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10052 : FcLB (evalCNF [[1, 5], [8, 14], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10053 : FcLB (evalCNF [[2, 6], [8, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1396

theorem s_K5_p_10054 : FcLB (evalCNF [[5], [2, 6], [8, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10053

theorem s_K5_p_10055 : FcLB (evalCNF [[1, 5], [8, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1399

theorem s_K5_p_10056 : FcLB (evalCNF [[6], [1, 5], [8, 14]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10055

theorem s_K5_p_10057 : FcLB (evalCNF [[5], [6], [8, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1214

theorem s_K5_p_10058 : FcLB (evalCNF [[1, 5], [2, 6], [8, 14], [5, 6, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_10051 s_K5_p_10052 s_K5_p_10054 s_K5_p_10056 s_K5_p_10057

theorem s_K5_p_10059 : FcLB (evalCNF [[1, 5], [2, 6], [3, 14], [8, 14], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10058

theorem s_K5_p_10060 : FcLB (evalCNF [[1, 5], [2, 6], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10061 : FcLB (evalCNF [[1, 5], [2, 6, 13], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10060

theorem s_K5_p_10062 : FcLB (evalCNF [[14], [1, 5], [2, 6, 13], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10061

theorem s_K5_p_10063 : FcLB (evalCNF [[2, 6, 13], [5, 6, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10044

theorem s_K5_p_10064 : FcLB (evalCNF [[1, 5], [2, 6, 13], [5, 6, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10063

theorem s_K5_p_10065 : FcLB (evalCNF [[8, 13], [2, 6, 13], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10031

theorem s_K5_p_10066 : FcLB (evalCNF [[1, 5], [8, 13], [2, 6, 13], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10065

theorem s_K5_p_10067 : FcLB (evalCNF [[3], [1, 5], [8, 13], [2, 6, 13], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10066

theorem s_K5_p_10068 : FcLB (evalCNF [[3, 14], [6, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10069 : FcLB (evalCNF [[5], [3, 14], [6, 13], [13, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10068

theorem s_K5_p_10070 : FcLB (evalCNF [[3, 14], [5, 6], [6, 13], [13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10071 : FcLB (evalCNF [[1, 5], [3, 14], [5, 6], [6, 13], [13, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_10069 s_K5_p_10070

theorem s_K5_p_10072 : FcLB (evalCNF [[1, 5], [3, 14], [5, 6], [13, 14], [2, 6, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10071

theorem s_K5_p_10073 : FcLB (evalCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]]) 10 :=
  have hn : isNormCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 1 false = [[5], [3, 14], [2, 6, 13], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [3, 14], [2, 6, 13], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 1 true = [[3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 2 false = [[1, 5], [3, 14], [6, 13], [5, 6, 8], [8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5], [3, 14], [6, 13], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 2 true = [[1, 5], [3, 14], [5, 6, 8], [8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [3, 14], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 3 false = [[14], [1, 5], [2, 6, 13], [5, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[14], [1, 5], [2, 6, 13], [5, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 3 true = [[1, 5], [2, 6, 13], [5, 6, 8], [8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [2, 6, 13], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 5 false = [[1], [3, 14], [6, 8], [2, 6, 13], [8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [3, 14], [6, 8], [2, 6, 13], [8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 5 true = [[3, 14], [2, 6, 13], [8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [2, 6, 13], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 6 false = [[1, 5], [2, 13], [3, 14], [5, 8], [8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [2, 13], [3, 14], [5, 8], [8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 6 true = [[1, 5], [3, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [3, 14], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 8 false = [[1, 5], [3, 14], [5, 6], [13, 14], [2, 6, 13]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [3, 14], [5, 6], [13, 14], [2, 6, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 8 true = [[1, 5], [3, 14], [2, 6, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [3, 14], [2, 6, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 13 false = [[1, 5], [2, 6], [3, 14], [8, 14], [5, 6, 8]] := rfl
  have hn0_13 : isNormCNF [[1, 5], [2, 6], [3, 14], [8, 14], [5, 6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 13 true = [[1, 5], [3, 14], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [3, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 14 false = [[3], [1, 5], [8, 13], [2, 6, 13], [5, 6, 8]] := rfl
  have hn0_14 : isNormCNF [[3], [1, 5], [8, 13], [2, 6, 13], [5, 6, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] 14 true = [[1, 5], [2, 6, 13], [5, 6, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [2, 6, 13], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 8, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_10046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10046)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10043) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10046) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10046)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10050) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10050) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10050) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10050) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10050)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10050) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10049) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10050) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10050)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10064) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10064)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10064) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10064)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10064) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10064)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10064) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10064)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10062) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10067) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10064) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_10064)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10072) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10048)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10048) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10067) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10048)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10072) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8096)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8096) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10067) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8096)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10072) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10072) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10072)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10072) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10072) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10067) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10072)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10067) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10059)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10074 : FcLB (evalCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10073

theorem s_K5_p_10075 : FcLB (evalCNF [[6, 12], [8, 14], [12, 14], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10076 : FcLB (evalCNF [[1, 5], [6, 12], [8, 14], [12, 14], [5, 6, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_586 s_K5_p_10075

theorem s_K5_p_10077 : FcLB (evalCNF [[5], [6, 12], [8, 14]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1215

theorem s_K5_p_10078 : FcLB (evalCNF [[1, 5], [6, 12], [8, 14], [5, 6, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_587 s_K5_p_10052 s_K5_p_10077 s_K5_p_10056 s_K5_p_10057

theorem s_K5_p_10079 : FcLB (evalCNF [[1, 5], [6, 12], [8, 14], [3, 12, 14], [5, 6, 8]]) 9 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_10076 s_K5_p_10078

theorem s_K5_p_10080 : FcLB (evalCNF [[1, 5], [6, 12], [3, 12, 14], [4, 8, 14], [5, 6, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10079

theorem s_K5_p_10081 : FcLB (evalCNF [[1, 5], [2, 6, 12], [3, 12, 14], [4, 8, 14], [5, 6, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10080

theorem s_K5_p_10082 : FcLB (evalCNF [[3, 12], [4, 8, 13], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9484

theorem s_K5_p_10083 : FcLB (evalCNF [[5], [3, 12], [4, 8, 13], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10082

theorem s_K5_p_10084 : FcLB (evalCNF [[8, 13], [5, 6, 8], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_448

theorem s_K5_p_10085 : FcLB (evalCNF [[4, 8, 13], [5, 6, 8], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10084

theorem s_K5_p_10086 : FcLB (evalCNF [[3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10085

theorem s_K5_p_10087 : FcLB (evalCNF [[6, 8], [4, 8, 13], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_448

theorem s_K5_p_10088 : FcLB (evalCNF [[3, 12], [6, 8], [4, 8, 13], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10087

theorem s_K5_p_10089 : FcLB (evalCNF [[1], [3, 12], [6, 8], [4, 8, 13], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10088

theorem s_K5_p_10090 : FcLB (evalCNF [[1, 5], [4, 8], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10091 : FcLB (evalCNF [[1, 5], [4, 8, 13], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10090

theorem s_K5_p_10092 : FcLB (evalCNF [[12], [1, 5], [4, 8, 13], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10091

theorem s_K5_p_10093 : FcLB (evalCNF [[1, 5], [4, 8, 13], [5, 6, 8], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10085

theorem s_K5_p_10094 : FcLB (evalCNF [[1, 5], [6, 13], [4, 8, 13], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10032

theorem s_K5_p_10095 : FcLB (evalCNF [[3], [1, 5], [6, 13], [4, 8, 13], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10094

theorem s_K5_p_10096 : FcLB (evalCNF [[3, 12], [8, 13], [5, 6, 8], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10084

theorem s_K5_p_10097 : FcLB (evalCNF [[1, 5], [3, 12], [8, 13], [5, 6, 8], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10096

theorem s_K5_p_10098 : FcLB (evalCNF [[1, 5], [3, 12], [5, 6, 8], [6, 12, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10099 : FcLB (evalCNF [[4, 13], [5, 6], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10100 : FcLB (evalCNF [[3, 12], [5, 6], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10101 : FcLB (evalCNF [[4, 13], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6431

theorem s_K5_p_10102 : FcLB (evalCNF [[12], [4, 13], [5, 6]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10101

theorem s_K5_p_10103 : FcLB (evalCNF [[3, 12], [5, 6]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6434

theorem s_K5_p_10104 : FcLB (evalCNF [[13], [3, 12], [5, 6]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10103

theorem s_K5_p_10105 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K5_p_10106 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10105

theorem s_K5_p_10107 : FcLB (evalCNF [[13], [5, 6]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10106

theorem s_K5_p_10108 : FcLB (evalCNF [[12], [13], [5, 6]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10107

theorem s_K5_p_10109 : FcLB (evalCNF [[3, 12], [4, 13], [5, 6], [6, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_10099 s_K5_p_10100 s_K5_p_10102 s_K5_p_10104 s_K5_p_10108

theorem s_K5_p_10110 : FcLB (evalCNF [[1, 5], [3, 12], [4, 13], [5, 6], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10109

theorem s_K5_p_10111 : FcLB (evalCNF [[4, 8], [6, 12], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10112 : FcLB (evalCNF [[1, 5], [6, 12], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10113 : FcLB (evalCNF [[4], [6, 12]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_467

theorem s_K5_p_10114 : FcLB (evalCNF [[4, 8], [6, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10113

theorem s_K5_p_10115 : FcLB (evalCNF [[5], [4, 8], [6, 12]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10114

theorem s_K5_p_10116 : FcLB (evalCNF [[1, 5], [6, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3100

theorem s_K5_p_10117 : FcLB (evalCNF [[8], [1, 5], [6, 12]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10116

theorem s_K5_p_10118 : FcLB (evalCNF [[8], [6, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_467

theorem s_K5_p_10119 : FcLB (evalCNF [[5], [8], [6, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10118

theorem s_K5_p_10120 : FcLB (evalCNF [[1, 5], [4, 8], [6, 12], [5, 6, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_10111 s_K5_p_10112 s_K5_p_10115 s_K5_p_10117 s_K5_p_10119

theorem s_K5_p_10121 : FcLB (evalCNF [[1, 5], [3, 12], [4, 8], [6, 12], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10120

theorem s_K5_p_10122 : FcLB (evalCNF [[3, 12], [8, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10123 : FcLB (evalCNF [[5], [3, 12], [8, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10122

theorem s_K5_p_10124 : FcLB (evalCNF [[3, 12], [5, 8], [8, 13], [12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10125 : FcLB (evalCNF [[1, 5], [3, 12], [5, 8], [8, 13], [12, 13]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_10123 s_K5_p_10124

theorem s_K5_p_10126 : FcLB (evalCNF [[1, 5], [3, 12], [5, 8], [12, 13], [4, 8, 13]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10125

theorem s_K5_p_10127 : FcLB (evalCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]]) 10 :=
  have hn : isNormCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 1 false = [[5], [3, 12], [4, 8, 13], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[5], [3, 12], [4, 8, 13], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 1 true = [[3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 3 false = [[12], [1, 5], [4, 8, 13], [5, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[12], [1, 5], [4, 8, 13], [5, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 3 true = [[1, 5], [4, 8, 13], [5, 6, 8], [6, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [4, 8, 13], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 4 false = [[1, 5], [3, 12], [8, 13], [5, 6, 8], [6, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[1, 5], [3, 12], [8, 13], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 4 true = [[1, 5], [3, 12], [5, 6, 8], [6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [3, 12], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 5 false = [[1], [3, 12], [6, 8], [4, 8, 13], [6, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[1], [3, 12], [6, 8], [4, 8, 13], [6, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 5 true = [[3, 12], [4, 8, 13], [6, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [4, 8, 13], [6, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 6 false = [[1, 5], [3, 12], [5, 8], [12, 13], [4, 8, 13]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [3, 12], [5, 8], [12, 13], [4, 8, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 6 true = [[1, 5], [3, 12], [4, 8, 13]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [3, 12], [4, 8, 13]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 8 false = [[1, 5], [3, 12], [4, 13], [5, 6], [6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [3, 12], [4, 13], [5, 6], [6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 8 true = [[1, 5], [3, 12], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [3, 12], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 12 false = [[3], [1, 5], [6, 13], [4, 8, 13], [5, 6, 8]] := rfl
  have hn0_12 : isNormCNF [[3], [1, 5], [6, 13], [4, 8, 13], [5, 6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 12 true = [[1, 5], [4, 8, 13], [5, 6, 8]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [4, 8, 13], [5, 6, 8]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 13 false = [[1, 5], [3, 12], [4, 8], [6, 12], [5, 6, 8]] := rfl
  have hn0_13 : isNormCNF [[1, 5], [3, 12], [4, 8], [6, 12], [5, 6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [6, 12, 13]] 13 true = [[1, 5], [3, 12], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [3, 12], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 6, 8, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_10086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10086)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10083) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10086) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10086)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10093) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10093) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10093) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10093) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10095) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10093) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_10093)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10092) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10093) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10093)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10098) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10098) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10098) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn0_12 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10098) (fg_km1_d2 hn hn1_12 hr1_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10098)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10097) (fg_km1_d2 hn hn0_13 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10098) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10121)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10095) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10089)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10089) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10121) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10089)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10095) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10126)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10126) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10121) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10126)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10095) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10110)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10110) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10121) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10110)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10095) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10095) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10121) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10095)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10128 : FcLB (evalCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10127

set_option maxHeartbeats 4000000 in
theorem s_K5_p_10129 : FcLB (evalCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 13 :=
  have hn : isNormCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 1 false = [[5], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 1 true = [[3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hr0_2 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 2 false = [[1, 5], [3, 12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5], [3, 12, 14], [5, 6, 8], [6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 2 true = [[1, 5], [3, 12, 14], [5, 6, 8], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5], [3, 12, 14], [5, 6, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 3 false = [[1, 5], [12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 5], [12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 3 true = [[1, 5], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 4 false = [[1, 5], [3, 12, 14], [5, 6, 8], [8, 13, 14], [2, 6, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[1, 5], [3, 12, 14], [5, 6, 8], [8, 13, 14], [2, 6, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 4 true = [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 5 false = [[1], [6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1], [6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 5 true = [[3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 6 false = [[1, 5], [5, 8], [2, 12, 13], [3, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[1, 5], [5, 8], [2, 12, 13], [3, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 6 true = [[1, 5], [3, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5], [3, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 8 false = [[1, 5], [5, 6], [3, 12, 14], [4, 13, 14], [2, 6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[1, 5], [5, 6], [3, 12, 14], [4, 13, 14], [2, 6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 8 true = [[1, 5], [3, 12, 14], [2, 6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 5], [3, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 12 false = [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 12 true = [[1, 5], [5, 6, 8], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 5], [5, 6, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 13 false = [[1, 5], [2, 6, 12], [3, 12, 14], [4, 8, 14], [5, 6, 8]] := rfl
  have hn0_13 : isNormCNF [[1, 5], [2, 6, 12], [3, 12, 14], [4, 8, 14], [5, 6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 13 true = [[1, 5], [3, 12, 14], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5], [3, 12, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 14 false = [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [2, 6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 5], [3, 12], [4, 8, 13], [5, 6, 8], [2, 6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] 14 true = [[1, 5], [5, 6, 8], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 5], [5, 6, 8], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 6, 8, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10026)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10022) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10026) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10026)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10028)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10028) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10028)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10036)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_10030) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10036) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10039) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10039)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10039) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10039) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10039) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10027)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10027) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10027)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8164)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8164) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8164)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10041)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10041) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10041)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10074) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10074)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10081) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10128) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10081)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10130 : FcLB (evalCNF [[1, 5], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10129

theorem s_K5_p_10131 : FcLB (evalCNF [[5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9152

theorem s_K5_p_10132 : FcLB (evalCNF [[3], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9152

theorem s_K5_p_10133 : FcLB (evalCNF [[3, 14], [6, 13], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10134 : FcLB (evalCNF [[3, 14], [6, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10133

theorem s_K5_p_10135 : FcLB (evalCNF [[3, 14], [5, 11], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10136 : FcLB (evalCNF [[3, 14], [5, 11], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10135

theorem s_K5_p_10137 : FcLB (evalCNF [[5], [3, 14], [6, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10133

theorem s_K5_p_10138 : FcLB (evalCNF [[6], [3, 14], [5, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10135

theorem s_K5_p_10139 : FcLB (evalCNF [[3], [5, 6], [6, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9150

theorem s_K5_p_10140 : FcLB (evalCNF [[3, 14], [5, 6], [6, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10139

theorem s_K5_p_10141 : FcLB (evalCNF [[3, 14], [6, 13], [5, 6, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10140

theorem s_K5_p_10142 : FcLB (evalCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 3 false = [[14], [5, 11], [6, 13], [5, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[14], [5, 11], [6, 13], [5, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 3 true = [[5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hr0_5 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 5 false = [[11], [3, 14], [6, 8], [6, 13]] := rfl
  have hn0_5 : isNormCNF [[11], [3, 14], [6, 8], [6, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 5 true = [[3, 14], [6, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [6, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 6 false = [[13], [3, 14], [5, 8], [5, 11]] := rfl
  have hn0_6 : isNormCNF [[13], [3, 14], [5, 8], [5, 11]] = true := rfl
  have hr1_6 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 6 true = [[3, 14], [5, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 8 false = [[3, 14], [5, 6], [5, 11], [6, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[3, 14], [5, 6], [5, 11], [6, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 8 true = [[3, 14], [5, 11], [6, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [5, 11], [6, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 11 false = [[5], [3, 14], [6, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [3, 14], [6, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 11 true = [[3, 14], [6, 13], [5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [6, 13], [5, 6, 8]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 13 false = [[6], [3, 14], [5, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [3, 14], [5, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 13 true = [[3, 14], [5, 11], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [5, 11], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 14 false = [[3], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [5, 11], [6, 13], [5, 6, 8], [8, 11, 13, 14]] 14 true = [[5, 11], [6, 13], [5, 6, 8]] := rfl
  have hn1_14 : isNormCNF [[5, 11], [6, 13], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [3, 5, 6, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10131) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10131) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10131) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10131) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10131) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10131)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_571) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10131) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_10131)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3785 rfl (le_of_ble rfl) s_K5_p_10134) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km5 hn hn1_11 hr0_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3785 rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10138) (fg_km5 hn hn1_13 hr0_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3785 rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10134)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10134) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10134)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km5 hn hn1_11 hr0_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6936 rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10138) (fg_km5 hn hn1_13 hr0_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6936 rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10136) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10136)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10138) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9362)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9362) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9362)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10138) (fg_km5 hn hn1_13 hr1_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10141 rfl (le_of_ble rfl) s_K5_p_10137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10137) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10138) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10138) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10132)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10143 : FcLB (evalCNF [[3, 14], [5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10142

theorem s_K5_p_10144 : FcLB (evalCNF [[3, 14], [6, 13], [5, 6, 8], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_597

theorem s_K5_p_10145 : FcLB (evalCNF [[3, 14], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10144

theorem s_K5_p_10146 : FcLB (evalCNF [[3, 14], [6, 13], [1, 5, 11], [5, 6, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10142

theorem s_K5_p_10147 : FcLB (evalCNF [[3, 14], [5, 11], [5, 6, 8], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_565

theorem s_K5_p_10148 : FcLB (evalCNF [[3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10147

theorem s_K5_p_10149 : FcLB (evalCNF [[5, 11], [5, 6, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_10150 : FcLB (evalCNF [[3, 14], [5, 11], [5, 6, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10149

theorem s_K5_p_10151 : FcLB (evalCNF [[2, 6], [3, 14], [5, 11], [5, 6, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10150

theorem s_K5_p_10152 : FcLB (evalCNF [[2, 6], [3, 14], [5, 6, 8], [8, 11, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10153 : FcLB (evalCNF [[3, 14], [1, 5, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3501

theorem s_K5_p_10154 : FcLB (evalCNF [[6], [3, 14], [1, 5, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10153

theorem s_K5_p_10155 : FcLB (evalCNF [[3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10150

theorem s_K5_p_10156 : FcLB (evalCNF [[3, 14], [5, 8], [1, 5, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6679

theorem s_K5_p_10157 : FcLB (evalCNF [[2], [3, 14], [5, 8], [1, 5, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10156

theorem s_K5_p_10158 : FcLB (evalCNF [[2, 6], [1, 5, 11], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10060

theorem s_K5_p_10159 : FcLB (evalCNF [[14], [2, 6], [1, 5, 11], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10158

theorem s_K5_p_10160 : FcLB (evalCNF [[2, 6], [5, 11], [5, 6, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10149

theorem s_K5_p_10161 : FcLB (evalCNF [[2, 6], [1, 5, 11], [5, 6, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10160

theorem s_K5_p_10162 : FcLB (evalCNF [[5, 11], [8, 11], [5, 6, 8]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_10163 : FcLB (evalCNF [[2, 6], [5, 11], [8, 11], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10162

theorem s_K5_p_10164 : FcLB (evalCNF [[2, 6], [8, 11], [1, 5, 11], [5, 6, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10163

theorem s_K5_p_10165 : FcLB (evalCNF [[3], [2, 6], [8, 11], [1, 5, 11], [5, 6, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10164

theorem s_K5_p_10166 : FcLB (evalCNF [[3, 14], [5, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10167 : FcLB (evalCNF [[6], [3, 14], [5, 11], [11, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10166

theorem s_K5_p_10168 : FcLB (evalCNF [[3, 14], [5, 6], [5, 11], [11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_10169 : FcLB (evalCNF [[2, 6], [3, 14], [5, 6], [5, 11], [11, 14]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_10167 s_K5_p_10168

theorem s_K5_p_10170 : FcLB (evalCNF [[2, 6], [3, 14], [5, 6], [11, 14], [1, 5, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10169

theorem s_K5_p_10171 : FcLB (evalCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]]) 10 :=
  have hn : isNormCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 1 false = [[2, 6], [3, 14], [5, 11], [5, 6, 8], [8, 11, 14]] := rfl
  have hr1_1 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 1 true = [[2, 6], [3, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 6], [3, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 2 false = [[6], [3, 14], [1, 5, 11], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[6], [3, 14], [1, 5, 11], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 2 true = [[3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_3 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 3 false = [[14], [2, 6], [1, 5, 11], [5, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[14], [2, 6], [1, 5, 11], [5, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 3 true = [[2, 6], [1, 5, 11], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_3 : isNormCNF [[2, 6], [1, 5, 11], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 5 false = [[1, 11], [2, 6], [3, 14], [6, 8], [8, 11, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [2, 6], [3, 14], [6, 8], [8, 11, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 5 true = [[2, 6], [3, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6], [3, 14], [8, 11, 14]] = true := rfl
  have hr0_6 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 6 false = [[2], [3, 14], [5, 8], [1, 5, 11], [8, 11, 14]] := rfl
  have hn0_6 : isNormCNF [[2], [3, 14], [5, 8], [1, 5, 11], [8, 11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 6 true = [[3, 14], [1, 5, 11], [8, 11, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [1, 5, 11], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 8 false = [[2, 6], [3, 14], [5, 6], [11, 14], [1, 5, 11]] := rfl
  have hn0_8 : isNormCNF [[2, 6], [3, 14], [5, 6], [11, 14], [1, 5, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 8 true = [[2, 6], [3, 14], [1, 5, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 6], [3, 14], [1, 5, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 11 false = [[1, 5], [2, 6], [3, 14], [8, 14], [5, 6, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [2, 6], [3, 14], [8, 14], [5, 6, 8]] = true := rfl
  have hr1_11 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 11 true = [[2, 6], [3, 14], [5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 6], [3, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 14 false = [[3], [2, 6], [8, 11], [1, 5, 11], [5, 6, 8]] := rfl
  have hn0_14 : isNormCNF [[3], [2, 6], [8, 11], [1, 5, 11], [5, 6, 8]] = true := rfl
  have hr1_14 : restrictCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] 14 true = [[2, 6], [1, 5, 11], [5, 6, 8]] := rfl
  have hn1_14 : isNormCNF [[2, 6], [1, 5, 11], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 8, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10151) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10152) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10152)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10155) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10155) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km4 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10155) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_10155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10155) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10155) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10155)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10154) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10155) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10155)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10161) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10161) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10161) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10161) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10161)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10159) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10165) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10161) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_10161)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10170) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_4973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4973)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4973) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10165) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4973)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10170) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10157) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10165) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10157)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10170) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10170) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10165) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10170)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10059) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10165) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10059)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10172 : FcLB (evalCNF [[5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10011

theorem s_K5_p_10173 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10172

theorem s_K5_p_10174 : FcLB (evalCNF [[3, 14], [5, 6], [5, 11], [2, 6, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9362

theorem s_K5_p_10175 : FcLB (evalCNF [[3, 14], [5, 6], [1, 5, 11], [2, 6, 13], [11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10174

theorem s_K5_p_10176 : FcLB (evalCNF [[1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10011

theorem s_K5_p_10177 : FcLB (evalCNF [[3], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10176

set_option maxHeartbeats 4000000 in
theorem s_K5_p_10178 : FcLB (evalCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 1 false = [[3, 14], [5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hr1_1 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 1 true = [[3, 14], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[3, 14], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 2 false = [[3, 14], [6, 13], [1, 5, 11], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[3, 14], [6, 13], [1, 5, 11], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 2 true = [[3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 3 false = [[14], [1, 5, 11], [2, 6, 13], [5, 6, 8]] := rfl
  have hn0_3 : isNormCNF [[14], [1, 5, 11], [2, 6, 13], [5, 6, 8]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 3 true = [[1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 5 false = [[1, 11], [3, 14], [6, 8], [2, 6, 13], [8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [3, 14], [6, 8], [2, 6, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 5 true = [[3, 14], [2, 6, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [2, 6, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 6 false = [[2, 13], [3, 14], [5, 8], [1, 5, 11], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[2, 13], [3, 14], [5, 8], [1, 5, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 6 true = [[3, 14], [1, 5, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[3, 14], [1, 5, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 8 false = [[3, 14], [5, 6], [1, 5, 11], [2, 6, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[3, 14], [5, 6], [1, 5, 11], [2, 6, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 8 true = [[3, 14], [1, 5, 11], [2, 6, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [1, 5, 11], [2, 6, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 11 false = [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [3, 14], [2, 6, 13], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 11 true = [[3, 14], [2, 6, 13], [5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [2, 6, 13], [5, 6, 8]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 13 false = [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 13 true = [[3, 14], [1, 5, 11], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [1, 5, 11], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 14 false = [[3], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [8, 11, 13, 14]] 14 true = [[1, 5, 11], [2, 6, 13], [5, 6, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 11], [2, 6, 13], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10143) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10145) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10145)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10148)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10146) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10148) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10148)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km3 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10173)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10173) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_10173)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_4943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_4943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_4943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_4943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4943) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_4943)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_8197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8197) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_8197)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10073)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10073) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10073)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10177) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10171)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10179 : FcLB (evalCNF [[3, 14], [1, 5, 11], [2, 6, 13], [5, 6, 8], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10178

theorem s_K5_p_10180 : FcLB (evalCNF [[3, 14], [1, 5, 11], [2, 6, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10179

theorem s_K5_p_10181 : FcLB (evalCNF [[5, 11], [6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_566

theorem s_K5_p_10182 : FcLB (evalCNF [[5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10181

theorem s_K5_p_10183 : FcLB (evalCNF [[6, 12], [12, 14], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_585

theorem s_K5_p_10184 : FcLB (evalCNF [[6, 12], [12, 14], [5, 6, 8], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3484 s_K5_p_10183

theorem s_K5_p_10185 : FcLB (evalCNF [[6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10184

theorem s_K5_p_10186 : FcLB (evalCNF [[2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10185

theorem s_K5_p_10187 : FcLB (evalCNF [[1, 5], [8, 14], [2, 6, 12], [3, 12, 14], [5, 6, 8]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10079

theorem s_K5_p_10188 : FcLB (evalCNF [[6, 12], [1, 5, 11], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10181

theorem s_K5_p_10189 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10155

theorem s_K5_p_10190 : FcLB (evalCNF [[2, 12], [5, 8], [1, 5, 11], [3, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6692

theorem s_K5_p_10191 : FcLB (evalCNF [[5, 11], [12, 14], [2, 6, 12], [5, 6, 8], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_566

theorem s_K5_p_10192 : FcLB (evalCNF [[12, 14], [1, 5, 11], [2, 6, 12], [5, 6, 8], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10191

theorem s_K5_p_10193 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [5, 6, 8], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10161

theorem s_K5_p_10194 : FcLB (evalCNF [[12], [5, 11], [8, 11], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10162

theorem s_K5_p_10195 : FcLB (evalCNF [[5, 11], [6, 12], [8, 11], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6825

theorem s_K5_p_10196 : FcLB (evalCNF [[3, 12], [5, 11], [6, 12], [8, 11], [5, 6, 8]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_10194 s_K5_p_10195

theorem s_K5_p_10197 : FcLB (evalCNF [[3, 12], [5, 11], [8, 11], [2, 6, 12], [5, 6, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10196

theorem s_K5_p_10198 : FcLB (evalCNF [[3, 12], [8, 11], [1, 5, 11], [2, 6, 12], [5, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10197

theorem s_K5_p_10199 : FcLB (evalCNF [[5, 6], [5, 11], [11, 14], [2, 6, 12], [3, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9372

theorem s_K5_p_10200 : FcLB (evalCNF [[5, 6], [11, 14], [1, 5, 11], [2, 6, 12], [3, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10199

set_option maxHeartbeats 4000000 in
theorem s_K5_p_10201 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]]) 12 :=
  have hn : isNormCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 1 false = [[5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 1 true = [[2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 2 false = [[6, 12], [1, 5, 11], [3, 12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 12], [1, 5, 11], [3, 12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 2 true = [[1, 5, 11], [3, 12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [3, 12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 3 false = [[12, 14], [1, 5, 11], [2, 6, 12], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [1, 5, 11], [2, 6, 12], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 3 true = [[1, 5, 11], [2, 6, 12], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [2, 6, 12], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 5 false = [[1, 11], [6, 8], [2, 6, 12], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [6, 8], [2, 6, 12], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 5 true = [[2, 6, 12], [3, 12, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 6, 12], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 6 false = [[2, 12], [5, 8], [1, 5, 11], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_6 : isNormCNF [[2, 12], [5, 8], [1, 5, 11], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 6 true = [[1, 5, 11], [3, 12, 14], [8, 11, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 8 false = [[5, 6], [11, 14], [1, 5, 11], [2, 6, 12], [3, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [11, 14], [1, 5, 11], [2, 6, 12], [3, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 8 true = [[1, 5, 11], [2, 6, 12], [3, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 11 false = [[1, 5], [8, 14], [2, 6, 12], [3, 12, 14], [5, 6, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [8, 14], [2, 6, 12], [3, 12, 14], [5, 6, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 11 true = [[2, 6, 12], [3, 12, 14], [5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 6, 12], [3, 12, 14], [5, 6, 8]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 12 false = [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 6], [3, 14], [1, 5, 11], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 12 true = [[1, 5, 11], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 11], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 14 false = [[3, 12], [8, 11], [1, 5, 11], [2, 6, 12], [5, 6, 8]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [8, 11], [1, 5, 11], [2, 6, 12], [5, 6, 8]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [8, 11, 14]] 14 true = [[1, 5, 11], [2, 6, 12], [5, 6, 8]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 11], [2, 6, 12], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 8, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_5035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10186)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10182) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10186) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10186)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10188) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10189) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10189)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10193) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10193) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10193) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10193) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10193) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_10192) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10193) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10198)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_5035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_5035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_5035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_5035)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5035) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10198) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_5035)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10190)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10190) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10198) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10190)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10200) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10198) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10200)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10187) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10198) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10187)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10171) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10198) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10171)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10202 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [5, 6, 8], [4, 8, 11, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10201

theorem s_K5_p_10203 : FcLB (evalCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [0, 5, 6, 8], [4, 8, 11, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10202

theorem s_K5_p_10204 : FcLB (evalCNF [[5, 11], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9153

theorem s_K5_p_10205 : FcLB (evalCNF [[3, 12], [5, 11], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10204

theorem s_K5_p_10206 : FcLB (evalCNF [[3, 12], [1, 5, 11], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10205

theorem s_K5_p_10207 : FcLB (evalCNF [[3, 12], [5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10205

theorem s_K5_p_10208 : FcLB (evalCNF [[3, 12], [0, 6, 8], [4, 8, 13], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10088

theorem s_K5_p_10209 : FcLB (evalCNF [[3, 12], [0, 6, 8], [6, 12, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10208

theorem s_K5_p_10210 : FcLB (evalCNF [[3, 12], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10209

theorem s_K5_p_10211 : FcLB (evalCNF [[1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7006

theorem s_K5_p_10212 : FcLB (evalCNF [[12], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10211

theorem s_K5_p_10213 : FcLB (evalCNF [[1, 5, 11], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10204

theorem s_K5_p_10214 : FcLB (evalCNF [[1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10213

theorem s_K5_p_10215 : FcLB (evalCNF [[3, 12], [5, 11], [5, 6, 8], [6, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9153

theorem s_K5_p_10216 : FcLB (evalCNF [[3, 12], [1, 5, 11], [5, 6, 8], [6, 12, 13], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10215

theorem s_K5_p_10217 : FcLB (evalCNF [[3, 12], [1, 5, 11], [6, 12, 13], [8, 11, 13], [0, 5, 6, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10216

theorem s_K5_p_10218 : FcLB (evalCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3541

theorem s_K5_p_10219 : FcLB (evalCNF [[3, 12], [0, 5, 6], [1, 5, 11], [4, 11, 13], [6, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_9492

theorem s_K5_p_10220 : FcLB (evalCNF [[1, 5], [3, 12], [4, 8, 13], [6, 12, 13], [0, 5, 6, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10127

theorem s_K5_p_10221 : FcLB (evalCNF [[6, 13], [1, 5, 11], [5, 6, 8], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_9152 s_K5_p_596

theorem s_K5_p_10222 : FcLB (evalCNF [[6, 13], [1, 5, 11], [5, 6, 8], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10221

theorem s_K5_p_10223 : FcLB (evalCNF [[6, 13], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10222

theorem s_K5_p_10224 : FcLB (evalCNF [[3], [6, 13], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10223

theorem s_K5_p_10225 : FcLB (evalCNF [[3, 12], [5, 11], [6, 12], [4, 8, 11], [5, 6, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10196

theorem s_K5_p_10226 : FcLB (evalCNF [[3, 12], [6, 12], [1, 5, 11], [4, 8, 11], [5, 6, 8]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10225

theorem s_K5_p_10227 : FcLB (evalCNF [[3, 12], [6, 12], [1, 5, 11], [4, 8, 11], [0, 5, 6, 8]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10226

set_option maxHeartbeats 4000000 in
theorem s_K5_p_10228 : FcLB (evalCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]]) 13 :=
  have hn : isNormCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 0 false = [[3, 12], [1, 5, 11], [5, 6, 8], [6, 12, 13], [4, 8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 0 true = [[3, 12], [1, 5, 11], [6, 12, 13], [4, 8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[3, 12], [1, 5, 11], [6, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 1 false = [[3, 12], [5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] := rfl
  have hn0_1 : isNormCNF [[3, 12], [5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr1_1 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 1 true = [[3, 12], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 12], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 3 false = [[12], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 3 true = [[1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr0_4 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 4 false = [[3, 12], [1, 5, 11], [6, 12, 13], [8, 11, 13], [0, 5, 6, 8]] := rfl
  have hn0_4 : isNormCNF [[3, 12], [1, 5, 11], [6, 12, 13], [8, 11, 13], [0, 5, 6, 8]] = true := rfl
  have hr1_4 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 4 true = [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8]] := rfl
  have hn1_4 : isNormCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8]] = true := rfl
  have hr0_5 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 5 false = [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 5 true = [[3, 12], [6, 12, 13], [4, 8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12], [6, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 6 false = [[3, 12], [12, 13], [0, 5, 8], [1, 5, 11], [4, 8, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[3, 12], [12, 13], [0, 5, 8], [1, 5, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 6 true = [[3, 12], [1, 5, 11], [4, 8, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[3, 12], [1, 5, 11], [4, 8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 8 false = [[3, 12], [0, 5, 6], [1, 5, 11], [4, 11, 13], [6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[3, 12], [0, 5, 6], [1, 5, 11], [4, 11, 13], [6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 8 true = [[3, 12], [1, 5, 11], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[3, 12], [1, 5, 11], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 11 false = [[1, 5], [3, 12], [4, 8, 13], [6, 12, 13], [0, 5, 6, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [3, 12], [4, 8, 13], [6, 12, 13], [0, 5, 6, 8]] = true := rfl
  have hr1_11 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 11 true = [[3, 12], [6, 12, 13], [0, 5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [6, 12, 13], [0, 5, 6, 8]] = true := rfl
  have hr0_12 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 12 false = [[3], [6, 13], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [6, 13], [1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 12 true = [[1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 13 false = [[3, 12], [6, 12], [1, 5, 11], [4, 8, 11], [0, 5, 6, 8]] := rfl
  have hn0_13 : isNormCNF [[3, 12], [6, 12], [1, 5, 11], [4, 8, 11], [0, 5, 6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[3, 12], [1, 5, 11], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13]] 13 true = [[3, 12], [1, 5, 11], [0, 5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[3, 12], [1, 5, 11], [0, 5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 6, 8, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_10210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10206)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10206) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km3 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10206)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10207) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10210) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10210)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_10214)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10212) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10214) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10214)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10217)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10217) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10217) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10218)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10218) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10218)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_7016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7016) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_7016)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10219) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10219)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10220)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10220) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10220)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10224) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10227) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10224)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10229 : FcLB (evalCNF [[3, 12], [1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10228

set_option maxHeartbeats 4000000 in
theorem s_K5_p_10230 : FcLB (evalCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 0 false = [[1, 5, 11], [3, 12, 14], [5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 0 true = [[1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 1 false = [[5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 1 true = [[3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 2 false = [[1, 5, 11], [3, 12, 14], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 5, 11], [3, 12, 14], [6, 12, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 2 true = [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [4, 8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 3 false = [[12, 14], [1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 3 true = [[1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 4 false = [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_4 : isNormCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_4 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 4 true = [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 5 false = [[1, 11], [0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[1, 11], [0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 5 true = [[3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 6 false = [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 6 true = [[1, 5, 11], [3, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 5, 11], [3, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 8 false = [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5, 6], [1, 5, 11], [3, 12, 14], [2, 6, 12, 13], [4, 11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 8 true = [[1, 5, 11], [3, 12, 14], [2, 6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 11], [3, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 11 false = [[1, 5], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 5], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 11 true = [[3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 12 false = [[3, 14], [1, 5, 11], [2, 6, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [1, 5, 11], [2, 6, 13], [0, 5, 6, 8], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 12 true = [[1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 5, 11], [0, 5, 6, 8], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 13 false = [[1, 5, 11], [2, 6, 12], [3, 12, 14], [0, 5, 6, 8], [4, 8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 5, 11], [2, 6, 12], [3, 12, 14], [0, 5, 6, 8], [4, 8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 13 true = [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 14 false = [[3, 12], [1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 5, 11], [3, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] 14 true = [[1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 5, 11], [0, 5, 6, 8], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km3 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km3 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km3 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10003)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10003) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10003)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10005)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10004) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10005) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10005)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10007)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10007) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10007)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_10010) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10016) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_10020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_10020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10020)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10020) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_10020) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3544)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6707)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_9377)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_9377)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_10130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10130)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10130) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10130)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_10180)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10180) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10180)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10203) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_10229) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_10203)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_10231 : FcLB (evalCNF [[5, 10], [5, 6, 8], [6, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_593

theorem s_K5_p_10232 : FcLB (evalCNF [[5, 10], [5, 6, 8], [6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10231

theorem s_K5_p_10233 : FcLB (evalCNF [[5, 10], [5, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10232

theorem s_K5_p_10234 : FcLB (evalCNF [[1, 5, 10], [5, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10233

theorem s_K5_p_10235 : FcLB (evalCNF [[5, 10], [0, 5, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10233

theorem s_K5_p_10236 : FcLB (evalCNF [[0, 5, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3851

theorem s_K5_p_10237 : FcLB (evalCNF [[1, 5, 10], [5, 6, 8], [6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10232

theorem s_K5_p_10238 : FcLB (evalCNF [[1, 5, 10], [6, 12, 13], [0, 5, 6, 8], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10237

theorem s_K5_p_10239 : FcLB (evalCNF [[5, 10], [5, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10231

theorem s_K5_p_10240 : FcLB (evalCNF [[1, 5, 10], [5, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10239

theorem s_K5_p_10241 : FcLB (evalCNF [[1, 5, 10], [10, 12, 14], [0, 5, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10240

theorem s_K5_p_10242 : FcLB (evalCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [3, 10, 12, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_593

theorem s_K5_p_10243 : FcLB (evalCNF [[5, 10], [5, 6, 8], [8, 13, 14], [2, 6, 12, 13], [3, 10, 12, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10242

theorem s_K5_p_10244 : FcLB (evalCNF [[1, 5, 10], [5, 6, 8], [8, 13, 14], [2, 6, 12, 13], [3, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10243

theorem s_K5_p_10245 : FcLB (evalCNF [[1, 5, 10], [8, 13, 14], [0, 5, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10244

theorem s_K5_p_10246 : FcLB (evalCNF [[5, 10], [6, 13], [3, 10, 14], [5, 6, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_575

theorem s_K5_p_10247 : FcLB (evalCNF [[5, 10], [2, 6, 13], [3, 10, 14], [5, 6, 8], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10246

theorem s_K5_p_10248 : FcLB (evalCNF [[2, 6, 13], [3, 10, 14], [5, 6, 8], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_10046

theorem s_K5_p_10249 : FcLB (evalCNF [[1, 10], [6, 8], [2, 6, 13], [3, 10, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3600

end FcKernel.Certs
