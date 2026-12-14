import FcKernel.CertHelpers
import FcKernel.Certs.COVER_W5_c0
import FcKernel.Certs.COVER_W5_c1
import FcKernel.Certs.COVER_W5_c2
import FcKernel.Certs.COVER_W5_c3

namespace FcKernel.Certs

theorem s_COVER_W5_1000 : FcLB (evalCNF [[3], [5, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_999

theorem s_COVER_W5_1001 : FcLB (evalCNF [[0], [3], [5, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1000

theorem s_COVER_W5_1002 : FcLB (evalCNF [[7], [1, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_71

theorem s_COVER_W5_1003 : FcLB (evalCNF [[0], [7], [1, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1002

theorem s_COVER_W5_1004 : FcLB (evalCNF [[0, 1], [1, 3]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1005 : FcLB (evalCNF [[8], [0, 1], [1, 3]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1004

theorem s_COVER_W5_1006 : FcLB (evalCNF [[5], [8], [0, 1], [1, 3]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1005

theorem s_COVER_W5_1007 : FcLB (evalCNF [[0, 1], [0, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1008 : FcLB (evalCNF [[3], [0, 1], [0, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1007

theorem s_COVER_W5_1009 : FcLB (evalCNF [[3], [7], [0, 1], [0, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1008

theorem s_COVER_W5_1010 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 false = [[1], [8], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 true = [[1, 3], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 false = [[0], [3], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 true = [[0, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 false = [[1], [5], [0, 8], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 8], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 true = [[0, 1], [0, 8], [5, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [5, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 false = [[3], [7], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 true = [[0, 1], [0, 8], [1, 3], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 3], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 false = [[5], [8], [0, 1], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 true = [[0, 1], [0, 8], [1, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 false = [[0], [7], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[0], [7], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 true = [[0, 1], [1, 3], [3, 5], [5, 7]] := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1001 rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_995)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_965 rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_950)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_950) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1003 rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_952)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1011 : FcLB (evalCNF [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1010

theorem s_COVER_W5_1012 : FcLB (evalCNF [[0, 4], [1, 3], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1013 : FcLB (evalCNF [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_477 s_COVER_W5_1012

theorem s_COVER_W5_1014 : FcLB (evalCNF [[0, 4], [7, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1015 : FcLB (evalCNF [[0, 4]]) 1 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_47

theorem s_COVER_W5_1016 : FcLB (evalCNF [[9], [0, 4]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1015

theorem s_COVER_W5_1017 : FcLB (evalCNF [[0, 4], [7, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1016

theorem s_COVER_W5_1018 : FcLB (evalCNF [[1], [0, 4], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1017

theorem s_COVER_W5_1019 : FcLB (evalCNF [[9], [1, 3]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_934

theorem s_COVER_W5_1020 : FcLB (evalCNF [[1, 3], [7, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1019

theorem s_COVER_W5_1021 : FcLB (evalCNF [[0], [1, 3], [7, 9]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1020

theorem s_COVER_W5_1022 : FcLB (evalCNF [[0], [7, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_338

theorem s_COVER_W5_1023 : FcLB (evalCNF [[0], [1], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1022

theorem s_COVER_W5_1024 : FcLB (evalCNF [[0, 4], [1, 3], [7, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 4) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1014 s_COVER_W5_356 s_COVER_W5_1018 s_COVER_W5_1021 s_COVER_W5_1023

theorem s_COVER_W5_1025 : FcLB (evalCNF [[7], [0, 4], [1, 3], [3, 4], [0, 1, 9]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_894

theorem s_COVER_W5_1026 : FcLB (evalCNF [[1, 3], [1, 9], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1027 : FcLB (evalCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1026

theorem s_COVER_W5_1028 : FcLB (evalCNF [[3], [0, 4]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1015

theorem s_COVER_W5_1029 : FcLB (evalCNF [[0, 4], [1, 3]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1028

theorem s_COVER_W5_1030 : FcLB (evalCNF [[5], [0, 4], [1, 3]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1029

theorem s_COVER_W5_1031 : FcLB (evalCNF [[0, 4], [1, 3], [5, 7], [3, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_968 s_COVER_W5_310 s_COVER_W5_971 s_COVER_W5_1030 s_COVER_W5_975

theorem s_COVER_W5_1032 : FcLB (evalCNF [[7], [0, 1], [0, 4], [1, 3], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_444

theorem s_COVER_W5_1033 : FcLB (evalCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]]) 9 :=
  have hn : isNormCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 0 false = [[4], [1, 3], [1, 9], [5, 7], [7, 9]] := rfl
  have hn0_0 : isNormCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr1_0 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 0 true = [[1, 3], [5, 7], [7, 9], [3, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [5, 7], [7, 9], [3, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 1 false = [[3], [0, 4], [0, 9], [5, 7], [7, 9]] := rfl
  have hr1_1 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 1 true = [[0, 4], [5, 7], [7, 9], [3, 4, 5]] := rfl
  have hr0_3 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 3 false = [[1], [0, 4], [4, 5], [5, 7], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [0, 4], [4, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 3 true = [[0, 4], [5, 7], [7, 9], [0, 1, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 4], [5, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_4 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 4 false = [[0], [1, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_4 : isNormCNF [[0], [1, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 4 true = [[1, 3], [5, 7], [7, 9], [0, 1, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [5, 7], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 5 false = [[7], [0, 4], [1, 3], [3, 4], [0, 1, 9]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 4], [1, 3], [3, 4], [0, 1, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 5 true = [[0, 4], [1, 3], [7, 9], [0, 1, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 4], [1, 3], [7, 9], [0, 1, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 7 false = [[5], [9], [0, 4], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 4], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 7 true = [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 4], [1, 3], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 9 false = [[7], [0, 1], [0, 4], [1, 3], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [0, 4], [1, 3], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] 9 true = [[0, 4], [1, 3], [5, 7], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[0, 4], [1, 3], [5, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_447) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_447)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_466) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_443) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_443)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_471) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_448) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_448)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_353) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_462) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_462)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1025) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1024) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1013)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1025) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1025) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1024) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1024)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1032) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1031) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1013) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1013)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1034 : FcLB (evalCNF [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_984

theorem s_COVER_W5_1035 : FcLB (evalCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 0 false = [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn0_0 : isNormCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr1_0 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 0 true = [[1, 3], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 1 false = [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 1 true = [[5, 7], [0, 4, 8], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [0, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 3 false = [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [5, 7], [0, 4, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 3 true = [[5, 7], [0, 1, 9], [0, 4, 8], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[5, 7], [0, 1, 9], [0, 4, 8], [7, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 4 false = [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 4 true = [[1, 3], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 5 false = [[7], [1, 3], [3, 4], [0, 1, 9], [0, 4, 8]] := rfl
  have hr1_5 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 5 true = [[1, 3], [0, 1, 9], [0, 4, 8], [7, 8, 9]] := rfl
  have hr0_7 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 7 false = [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 3], [8, 9], [0, 1, 9], [0, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 7 true = [[1, 3], [0, 1, 9], [0, 4, 8], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [0, 1, 9], [0, 4, 8], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 8 false = [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 8 true = [[1, 3], [5, 7], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [5, 7], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 9 false = [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [5, 7], [0, 1, 9], [0, 4, 8], [3, 4, 5], [7, 8, 9]] 9 true = [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [5, 7], [0, 4, 8], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_946)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_946)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_946) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_978)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_985) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_900) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_900)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_981) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_982) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_905) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_905)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_978)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_989) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_893) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_893)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1034) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_901) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_901)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1011) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_977)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1036 : FcLB (evalCNF [[3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_498

theorem s_COVER_W5_1037 : FcLB (evalCNF [[0, 1, 9], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1036

theorem s_COVER_W5_1038 : FcLB (evalCNF [[0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_28

theorem s_COVER_W5_1039 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8], [0, 4, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1040 : FcLB (evalCNF [[4, 8], [5, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1041 : FcLB (evalCNF [[5, 7], [7, 8], [0, 4, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1040

theorem s_COVER_W5_1042 : FcLB (evalCNF [[5, 7], [7, 8], [0, 4, 8], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1039 s_COVER_W5_1041

theorem s_COVER_W5_1043 : FcLB (evalCNF [[5, 7], [7, 8], [3, 4, 5], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1042

theorem s_COVER_W5_1044 : FcLB (evalCNF [[0, 1], [0, 8], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1045 : FcLB (evalCNF [[0, 1], [1, 3], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1046 : FcLB (evalCNF [[8], [3, 5], [5, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_645

theorem s_COVER_W5_1047 : FcLB (evalCNF [[1], [8], [3, 5], [5, 7]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1046

theorem s_COVER_W5_1048 : FcLB (evalCNF [[0, 8], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_W5_1049 : FcLB (evalCNF [[5], [0, 8], [7, 8]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1048

theorem s_COVER_W5_1050 : FcLB (evalCNF [[1], [5], [0, 8], [7, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1049

theorem s_COVER_W5_1051 : FcLB (evalCNF [[0], [1, 3], [3, 5]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_135

theorem s_COVER_W5_1052 : FcLB (evalCNF [[0], [7], [1, 3], [3, 5]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1051

theorem s_COVER_W5_1053 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 false = [[1], [8], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 true = [[1, 3], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 false = [[0], [3], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 true = [[0, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 false = [[1], [5], [0, 8], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 8], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 true = [[0, 1], [0, 8], [5, 7], [7, 8]] := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 false = [[3], [7], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 true = [[0, 1], [0, 8], [1, 3], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 3], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 false = [[5], [8], [0, 1], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 true = [[0, 1], [0, 8], [1, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 false = [[0], [7], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[0], [7], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 true = [[0, 1], [1, 3], [3, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1047 rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_998)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_998) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1009 rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_995) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1006 rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_997)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_996) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1052 rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_997) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1054 : FcLB (evalCNF [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1053

theorem s_COVER_W5_1055 : FcLB (evalCNF [[0, 1], [1, 2, 3], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_798

theorem s_COVER_W5_1056 : FcLB (evalCNF [[0, 1], [7, 8], [1, 2, 3], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1055

theorem s_COVER_W5_1057 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_870

theorem s_COVER_W5_1058 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_26

theorem s_COVER_W5_1059 : FcLB (evalCNF [[0, 1], [1, 2], [7, 8], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1058

theorem s_COVER_W5_1060 : FcLB (evalCNF [[4, 5], [5, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1061 : FcLB (evalCNF [[2], [4, 5], [5, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1060

theorem s_COVER_W5_1062 : FcLB (evalCNF [[1, 2], [4, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1061

theorem s_COVER_W5_1063 : FcLB (evalCNF [[0, 1], [1, 2], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_864

theorem s_COVER_W5_1064 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1063

theorem s_COVER_W5_1065 : FcLB (evalCNF [[0], [4, 5], [5, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1060

theorem s_COVER_W5_1066 : FcLB (evalCNF [[0, 1], [4, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1065

theorem s_COVER_W5_1067 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_859

theorem s_COVER_W5_1068 : FcLB (evalCNF [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1067

theorem s_COVER_W5_1069 : FcLB (evalCNF [[0, 1], [1, 2], [7, 8], [0, 2, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_839

theorem s_COVER_W5_1070 : FcLB (evalCNF [[5], [0, 1], [1, 2], [7, 8], [0, 2, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1069

theorem s_COVER_W5_1071 : FcLB (evalCNF [[0], [2], [4, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1065

theorem s_COVER_W5_1072 : FcLB (evalCNF [[1], [4, 5], [5, 7], [7, 8], [2, 4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_852

theorem s_COVER_W5_1073 : FcLB (evalCNF [[1], [4, 5], [5, 7], [7, 8], [0, 4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1039

theorem s_COVER_W5_1074 : FcLB (evalCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 0 false = [[1], [4, 5], [5, 7], [7, 8], [2, 4, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [4, 5], [5, 7], [7, 8], [2, 4, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 0 true = [[1, 2], [4, 5], [5, 7], [7, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 1 false = [[0], [2], [4, 5], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [4, 5], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 1 true = [[4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 2 false = [[1], [4, 5], [5, 7], [7, 8], [0, 4, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [4, 5], [5, 7], [7, 8], [0, 4, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 2 true = [[0, 1], [4, 5], [5, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 4 false = [[5], [0, 1], [1, 2], [7, 8], [0, 2, 8]] := rfl
  have hn0_4 : isNormCNF [[5], [0, 1], [1, 2], [7, 8], [0, 2, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 4 true = [[0, 1], [1, 2], [5, 7], [7, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [1, 2], [5, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 5 false = [[4], [7], [0, 1], [1, 2]] := rfl
  have hn0_5 : isNormCNF [[4], [7], [0, 1], [1, 2]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 5 true = [[0, 1], [1, 2], [7, 8], [0, 2, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [1, 2], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 7 false = [[5], [8], [0, 1], [1, 2]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 2]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 7 true = [[0, 1], [1, 2], [4, 5], [0, 2, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 8 false = [[7], [0, 1], [1, 2], [4, 5], [0, 2, 4]] := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] 8 true = [[0, 1], [1, 2], [4, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [4, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1057) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1062) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1062)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1062)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1062) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1062) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1062)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1072) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1062)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1057) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1057)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1057) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1057) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1057)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1071) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1057)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1073) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1066)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1073) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1066) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1073) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1064) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1066) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1073) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1066)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km4 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1059)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km4 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1064) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1064)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1070) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1064) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1059)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_8 rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1059) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1059)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1068) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1064)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1075 : FcLB (evalCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 false = [[1], [8], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 0 true = [[1, 3], [3, 5], [5, 7], [7, 8]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 false = [[0], [3], [5, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [3], [5, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 1 true = [[0, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 false = [[1], [5], [0, 8], [7, 8]] := rfl
  have hn0_3 : isNormCNF [[1], [5], [0, 8], [7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 3 true = [[0, 1], [0, 8], [5, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [5, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 false = [[3], [7], [0, 1], [0, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 1], [0, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 5 true = [[0, 1], [0, 8], [1, 3], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 8], [1, 3], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 false = [[5], [8], [0, 1], [1, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 7 true = [[0, 1], [0, 8], [1, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [0, 8], [1, 3], [3, 5]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 false = [[0], [7], [1, 3], [3, 5]] := rfl
  have hn0_8 : isNormCNF [[0], [7], [1, 3], [3, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 3], [3, 5], [5, 7], [7, 8]] 8 true = [[0, 1], [1, 3], [3, 5], [5, 7]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_954 rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_949) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_949)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_959 rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_948) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_948)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1050 rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1044) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1044)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_962 rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_951) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_951)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_956 rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_947) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_947)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1076 : FcLB (evalCNF [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1075

theorem s_COVER_W5_1077 : FcLB (evalCNF [[0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_807

theorem s_COVER_W5_1078 : FcLB (evalCNF [[7], [0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1077

theorem s_COVER_W5_1079 : FcLB (evalCNF [[5, 7], [7, 8], [2, 4, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1040

theorem s_COVER_W5_1080 : FcLB (evalCNF [[5, 7], [7, 8], [2, 4, 8], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_852 s_COVER_W5_1079

theorem s_COVER_W5_1081 : FcLB (evalCNF [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1080

theorem s_COVER_W5_1082 : FcLB (evalCNF [[2, 3], [5, 7], [7, 8], [3, 4, 5]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1083 : FcLB (evalCNF [[0], [2, 3], [5, 7], [7, 8], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1082

theorem s_COVER_W5_1084 : FcLB (evalCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]]) 11 :=
  have hn : isNormCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 0 false = [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]] := rfl
  have hn0_0 : isNormCNF [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 0 true = [[5, 7], [7, 8], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[5, 7], [7, 8], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 1 false = [[0], [2, 3], [5, 7], [7, 8], [3, 4, 5]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [5, 7], [7, 8], [3, 4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 1 true = [[5, 7], [7, 8], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [7, 8], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 2 false = [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] := rfl
  have hn0_2 : isNormCNF [[0, 1], [1, 3], [5, 7], [7, 8], [0, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 2 true = [[0, 1], [5, 7], [7, 8], [3, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [5, 7], [7, 8], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 3 false = [[0, 1], [1, 2], [4, 5], [5, 7], [7, 8], [0, 2, 4, 8]] := rfl
  have hr1_3 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 3 true = [[0, 1], [5, 7], [7, 8], [0, 2, 4, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [5, 7], [7, 8], [0, 2, 4, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 4 false = [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 4 true = [[0, 1], [5, 7], [7, 8], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 5 false = [[7], [0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 1], [3, 4], [1, 2, 3], [0, 2, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 5 true = [[0, 1], [7, 8], [1, 2, 3], [0, 2, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [7, 8], [1, 2, 3], [0, 2, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 7 false = [[5], [8], [0, 1], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8], [0, 1], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 7 true = [[0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 8 false = [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [5, 7], [7, 8], [1, 2, 3], [3, 4, 5], [0, 2, 4, 8]] 8 true = [[0, 1], [5, 7], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [5, 7], [1, 2, 3], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1043) (fg_km6 hn hn1_0 hr1_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1083 rfl (le_of_ble rfl) s_COVER_W5_1043) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1043)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1076)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km4 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km4 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1081) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km4 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1043) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km4 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1043) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1043)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1043) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1043)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km4 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1074)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km4 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1076) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1074)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km3 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1074) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1074)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1038)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1054)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1056) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1078) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1056) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1056)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km4 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_814) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1038)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1085 : FcLB (evalCNF [[2, 3], [3, 4], [2, 4, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_189

theorem s_COVER_W5_1086 : FcLB (evalCNF [[2, 3], [2, 4, 8], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1085

theorem s_COVER_W5_1087 : FcLB (evalCNF [[1, 2, 3], [2, 4, 8], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1086

theorem s_COVER_W5_1088 : FcLB (evalCNF [[1, 9], [1, 2, 3], [2, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1087

theorem s_COVER_W5_1089 : FcLB (evalCNF [[1, 9], [2, 8], [8, 9], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1090 : FcLB (evalCNF [[1, 9], [2, 8], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1091 : FcLB (evalCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1089 s_COVER_W5_1090

theorem s_COVER_W5_1092 : FcLB (evalCNF [[1, 9], [1, 2, 3], [2, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1091

theorem s_COVER_W5_1093 : FcLB (evalCNF [[4, 8], [5, 7], [7, 8], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1094 : FcLB (evalCNF [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1093 s_COVER_W5_933

theorem s_COVER_W5_1095 : FcLB (evalCNF [[5, 7], [2, 4, 8], [3, 4, 5], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1094

theorem s_COVER_W5_1096 : FcLB (evalCNF [[1, 9], [1, 2, 3], [2, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1091

theorem s_COVER_W5_1097 : FcLB (evalCNF [[2, 3], [3, 4], [2, 4, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_247

theorem s_COVER_W5_1098 : FcLB (evalCNF [[3, 4], [1, 2, 3], [2, 4, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1097

theorem s_COVER_W5_1099 : FcLB (evalCNF [[1, 2, 3], [2, 4, 8], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1098

theorem s_COVER_W5_1100 : FcLB (evalCNF [[5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1099

theorem s_COVER_W5_1101 : FcLB (evalCNF [[4, 8], [5, 7], [3, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1102 : FcLB (evalCNF [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_944 s_COVER_W5_1101

theorem s_COVER_W5_1103 : FcLB (evalCNF [[4, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_0

theorem s_COVER_W5_1104 : FcLB (evalCNF [[3], [4, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1103

theorem s_COVER_W5_1105 : FcLB (evalCNF [[1, 3], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1104

theorem s_COVER_W5_1106 : FcLB (evalCNF [[5], [1, 3], [4, 8]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1105

theorem s_COVER_W5_1107 : FcLB (evalCNF [[5, 7]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_584

theorem s_COVER_W5_1108 : FcLB (evalCNF [[3], [5, 7]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1107

theorem s_COVER_W5_1109 : FcLB (evalCNF [[1, 3], [5, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1108

theorem s_COVER_W5_1110 : FcLB (evalCNF [[4], [1, 3], [5, 7]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1109

theorem s_COVER_W5_1111 : FcLB (evalCNF [[4], [1, 3]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_934

theorem s_COVER_W5_1112 : FcLB (evalCNF [[4], [5], [1, 3]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1111

theorem s_COVER_W5_1113 : FcLB (evalCNF [[1, 3], [4, 8], [5, 7], [3, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_969 s_COVER_W5_968 s_COVER_W5_1106 s_COVER_W5_1110 s_COVER_W5_1112

theorem s_COVER_W5_1114 : FcLB (evalCNF [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1093

theorem s_COVER_W5_1115 : FcLB (evalCNF [[1, 3], [1, 9], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1116 : FcLB (evalCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1115

theorem s_COVER_W5_1117 : FcLB (evalCNF [[1, 9], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1118 : FcLB (evalCNF [[7], [1, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_921

theorem s_COVER_W5_1119 : FcLB (evalCNF [[1, 9], [5, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1118

theorem s_COVER_W5_1120 : FcLB (evalCNF [[8], [1, 9], [5, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1119

theorem s_COVER_W5_1121 : FcLB (evalCNF [[7], [4, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1103

theorem s_COVER_W5_1122 : FcLB (evalCNF [[4, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1121

theorem s_COVER_W5_1123 : FcLB (evalCNF [[9], [4, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1122

theorem s_COVER_W5_1124 : FcLB (evalCNF [[9], [5, 7]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1107

theorem s_COVER_W5_1125 : FcLB (evalCNF [[8], [9], [5, 7]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1124

theorem s_COVER_W5_1126 : FcLB (evalCNF [[1, 9], [4, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1117 s_COVER_W5_898 s_COVER_W5_1120 s_COVER_W5_1123 s_COVER_W5_1125

theorem s_COVER_W5_1127 : FcLB (evalCNF [[1], [4, 5], [4, 8], [5, 7], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_907

theorem s_COVER_W5_1128 : FcLB (evalCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]]) 9 :=
  have hn : isNormCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 1 false = [[3], [9], [4, 8], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[3], [9], [4, 8], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 1 true = [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 3 false = [[1], [4, 5], [4, 8], [5, 7], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1], [4, 5], [4, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 3 true = [[1, 9], [4, 8], [5, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [4, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 4 false = [[8], [1, 3], [1, 9], [3, 5], [5, 7]] := rfl
  have hn0_4 : isNormCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]] = true := rfl
  have hr1_4 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 4 true = [[1, 3], [1, 9], [5, 7], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 3], [1, 9], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 5 false = [[7], [1, 3], [1, 9], [3, 4], [4, 8]] := rfl
  have hr1_5 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 5 true = [[1, 3], [1, 9], [4, 8], [7, 8, 9]] := rfl
  have hr0_7 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 7 false = [[5], [1, 3], [1, 9], [4, 8], [8, 9]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 3], [1, 9], [4, 8], [8, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 7 true = [[1, 3], [1, 9], [4, 8], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[1, 3], [1, 9], [4, 8], [3, 4, 5]] = true := rfl
  have hr0_8 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 8 false = [[4], [1, 3], [1, 9], [5, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[4], [1, 3], [1, 9], [5, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 8 true = [[1, 3], [1, 9], [5, 7], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 3], [1, 9], [5, 7], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 9 false = [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [4, 8], [5, 7], [7, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] 9 true = [[1, 3], [4, 8], [5, 7], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[1, 3], [4, 8], [5, 7], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [1, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1127) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1126) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1102) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1102) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1102) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1102) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1102)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1114) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1113) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1102) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1102)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1114) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1113) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1114) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1113)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_910) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_910)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_929) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_906) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_906)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_932) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_911) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_911)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1027) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_925) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_925)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1129 : FcLB (evalCNF [[1, 9], [5, 7]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1124

theorem s_COVER_W5_1130 : FcLB (evalCNF [[8], [1, 9], [5, 7]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1129

theorem s_COVER_W5_1131 : FcLB (evalCNF [[9], [4, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1103

theorem s_COVER_W5_1132 : FcLB (evalCNF [[1, 9], [4, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1131

theorem s_COVER_W5_1133 : FcLB (evalCNF [[7], [1, 9], [4, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1132

theorem s_COVER_W5_1134 : FcLB (evalCNF [[7], [8], [1, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1118

theorem s_COVER_W5_1135 : FcLB (evalCNF [[1, 9], [4, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_913 s_COVER_W5_912 s_COVER_W5_1130 s_COVER_W5_1133 s_COVER_W5_1134

theorem s_COVER_W5_1136 : FcLB (evalCNF [[1, 9], [5, 7], [2, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1135

theorem s_COVER_W5_1137 : FcLB (evalCNF [[1, 9], [5, 7], [2, 4, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1135

theorem s_COVER_W5_1138 : FcLB (evalCNF [[5, 7], [7, 8], [3, 4, 5]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1060

theorem s_COVER_W5_1139 : FcLB (evalCNF [[5, 7], [7, 8], [2, 4, 8], [3, 4, 5]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1093 s_COVER_W5_1138

theorem s_COVER_W5_1140 : FcLB (evalCNF [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1139

theorem s_COVER_W5_1141 : FcLB (evalCNF [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1139

theorem s_COVER_W5_1142 : FcLB (evalCNF [[3, 4], [1, 2, 3], [2, 4, 8]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_519

theorem s_COVER_W5_1143 : FcLB (evalCNF [[1, 9], [3, 4], [1, 2, 3], [2, 4, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1142

theorem s_COVER_W5_1144 : FcLB (evalCNF [[7], [1, 9], [3, 4], [1, 2, 3], [2, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1143

theorem s_COVER_W5_1145 : FcLB (evalCNF [[1, 2], [1, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1146 : FcLB (evalCNF [[1, 9], [8, 9], [1, 2, 3]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1145

theorem s_COVER_W5_1147 : FcLB (evalCNF [[1, 9], [8, 9], [1, 2, 3], [2, 4, 8]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1089 s_COVER_W5_1146

theorem s_COVER_W5_1148 : FcLB (evalCNF [[5], [1, 9], [8, 9], [1, 2, 3], [2, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1147

theorem s_COVER_W5_1149 : FcLB (evalCNF [[2, 3], [2, 4, 8], [3, 4, 5]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_227

theorem s_COVER_W5_1150 : FcLB (evalCNF [[2, 3], [5, 7], [2, 4, 8], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1149

theorem s_COVER_W5_1151 : FcLB (evalCNF [[9], [2, 3], [5, 7], [2, 4, 8], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1150

theorem s_COVER_W5_1152 : FcLB (evalCNF [[1, 2], [1, 9], [4, 5], [5, 7], [2, 4, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_774

theorem s_COVER_W5_1153 : FcLB (evalCNF [[2, 8], [3, 5], [5, 7], [1, 2, 3]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1154 : FcLB (evalCNF [[1, 9], [2, 8], [8, 9], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1155 : FcLB (evalCNF [[1, 9], [2, 8], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1156 : FcLB (evalCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1154 s_COVER_W5_1155

theorem s_COVER_W5_1157 : FcLB (evalCNF [[1, 9], [3, 5], [5, 7], [1, 2, 3]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1158 : FcLB (evalCNF [[2, 8], [3, 5], [5, 7], [7, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1159 : FcLB (evalCNF [[2, 8], [3, 5], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1160 : FcLB (evalCNF [[1, 9], [3, 5], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1161 : FcLB (evalCNF [[2, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_17

theorem s_COVER_W5_1162 : FcLB (evalCNF [[3], [2, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1161

theorem s_COVER_W5_1163 : FcLB (evalCNF [[2, 8], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1162

theorem s_COVER_W5_1164 : FcLB (evalCNF [[1], [2, 8], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1163

theorem s_COVER_W5_1165 : FcLB (evalCNF [[3], [1, 9]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_921

theorem s_COVER_W5_1166 : FcLB (evalCNF [[1, 9], [3, 5]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1165

theorem s_COVER_W5_1167 : FcLB (evalCNF [[2], [1, 9], [3, 5]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1166

theorem s_COVER_W5_1168 : FcLB (evalCNF [[3, 5]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_183

theorem s_COVER_W5_1169 : FcLB (evalCNF [[2], [3, 5]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1168

theorem s_COVER_W5_1170 : FcLB (evalCNF [[1], [2], [3, 5]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1169

theorem s_COVER_W5_1171 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1159 s_COVER_W5_1160 s_COVER_W5_1164 s_COVER_W5_1167 s_COVER_W5_1170

theorem s_COVER_W5_1172 : FcLB (evalCNF [[1, 9], [3, 5], [5, 7], [7, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1173 : FcLB (evalCNF [[1, 9], [3, 5], [5, 7], [7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1174 : FcLB (evalCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1173

theorem s_COVER_W5_1175 : FcLB (evalCNF [[2, 8], [3, 5], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1176 : FcLB (evalCNF [[1], [2, 8], [3, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1175

theorem s_COVER_W5_1177 : FcLB (evalCNF [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1089

theorem s_COVER_W5_1178 : FcLB (evalCNF [[2, 3], [2, 8], [3, 5], [5, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1179 : FcLB (evalCNF [[9], [2, 3], [2, 8], [3, 5], [5, 7]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1178

theorem s_COVER_W5_1180 : FcLB (evalCNF [[1, 9], [2, 8], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1181 : FcLB (evalCNF [[9], [2, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1161

theorem s_COVER_W5_1182 : FcLB (evalCNF [[1, 9], [2, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1181

theorem s_COVER_W5_1183 : FcLB (evalCNF [[7], [1, 9], [2, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1182

theorem s_COVER_W5_1184 : FcLB (evalCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_913 s_COVER_W5_1180 s_COVER_W5_1130 s_COVER_W5_1183 s_COVER_W5_1134

theorem s_COVER_W5_1185 : FcLB (evalCNF [[1, 2], [1, 9], [2, 8], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1186 : FcLB (evalCNF [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1185

theorem s_COVER_W5_1187 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 false = [[9], [2, 3], [2, 8], [3, 5], [5, 7]] := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 true = [[2, 8], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 false = [[8], [1, 3], [1, 9], [3, 5], [5, 7]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 true = [[1, 9], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 false = [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 true = [[1, 9], [2, 8], [5, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 false = [[3], [7], [1, 9], [2, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [1, 9], [2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 true = [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 false = [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 true = [[1, 9], [2, 8], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn0_8 : isNormCNF [[2], [1, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 true = [[1, 9], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 5], [5, 7], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 false = [[1], [2, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 true = [[2, 8], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hn1_9 : isNormCNF [[2, 8], [3, 5], [5, 7], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1156) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_927) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1186) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1156) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1184) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1177) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1171) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1177) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1171)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1177) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1171) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1156) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1156) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1156)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1156) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1156)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1176) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1188 : FcLB (evalCNF [[7], [1, 9], [3, 4], [1, 2, 3], [2, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1143

theorem s_COVER_W5_1189 : FcLB (evalCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 1 false = [[9], [2, 3], [5, 7], [2, 4, 8], [3, 4, 5]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [5, 7], [2, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 1 true = [[5, 7], [2, 4, 8], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [2, 4, 8], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 2 false = [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[1, 3], [1, 9], [4, 8], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 2 true = [[1, 9], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 3 false = [[1, 2], [1, 9], [4, 5], [5, 7], [2, 4, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [1, 9], [4, 5], [5, 7], [2, 4, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 3 true = [[1, 9], [5, 7], [2, 4, 8], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [5, 7], [2, 4, 8], [7, 8, 9]] = true := rfl
  have hr0_4 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 4 false = [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 4 true = [[1, 9], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[1, 9], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 5 false = [[7], [1, 9], [3, 4], [1, 2, 3], [2, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [1, 9], [3, 4], [1, 2, 3], [2, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 5 true = [[1, 9], [1, 2, 3], [2, 4, 8], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [1, 2, 3], [2, 4, 8], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 7 false = [[5], [1, 9], [8, 9], [1, 2, 3], [2, 4, 8]] := rfl
  have hr1_7 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 7 true = [[1, 9], [1, 2, 3], [2, 4, 8], [3, 4, 5]] := rfl
  have hr0_8 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 8 false = [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 8 true = [[1, 9], [5, 7], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [5, 7], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 9 false = [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[1], [5, 7], [7, 8], [2, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5], [7, 8, 9]] 9 true = [[5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [1, 2, 3], [2, 4, 8], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1095)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1095) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1095)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1095) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1095)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1096) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1144) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1092)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1095) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1095)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1152) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1137)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1187) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1128)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1128) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1187) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1152) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1187) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1096) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km2_d2 hn hn1_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1152) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1137)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1096) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1187) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_813)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1188) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1096) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1096)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1148) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1088) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1088)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1141) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1140) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1100)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1190 : FcLB (evalCNF [[1, 2], [1, 9], [2, 8], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1191 : FcLB (evalCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_1190 s_COVER_W5_1180

theorem s_COVER_W5_1192 : FcLB (evalCNF [[2, 8], [5, 7], [7, 8, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1193 : FcLB (evalCNF [[7], [2, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1161

theorem s_COVER_W5_1194 : FcLB (evalCNF [[2, 8], [5, 7]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1193

theorem s_COVER_W5_1195 : FcLB (evalCNF [[9], [2, 8], [5, 7]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1194

theorem s_COVER_W5_1196 : FcLB (evalCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1117 s_COVER_W5_1192 s_COVER_W5_1120 s_COVER_W5_1195 s_COVER_W5_1125

theorem s_COVER_W5_1197 : FcLB (evalCNF [[2, 8], [3, 5], [5, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1198 : FcLB (evalCNF [[1], [2, 8], [3, 5], [5, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1197

theorem s_COVER_W5_1199 : FcLB (evalCNF [[2, 8], [3, 5], [1, 2, 3]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1200 : FcLB (evalCNF [[2, 8], [3, 5]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1169

theorem s_COVER_W5_1201 : FcLB (evalCNF [[1], [2, 8], [3, 5]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1200

theorem s_COVER_W5_1202 : FcLB (evalCNF [[2], [1, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_921

theorem s_COVER_W5_1203 : FcLB (evalCNF [[1, 9], [2, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1202

theorem s_COVER_W5_1204 : FcLB (evalCNF [[3], [1, 9], [2, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1203

theorem s_COVER_W5_1205 : FcLB (evalCNF [[1], [3], [2, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1162

theorem s_COVER_W5_1206 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_W5_1199 s_COVER_W5_1155 s_COVER_W5_1201 s_COVER_W5_1204 s_COVER_W5_1205

theorem s_COVER_W5_1207 : FcLB (evalCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]]) 9 :=
  have hn : isNormCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 false = [[9], [2, 3], [2, 8], [3, 5], [5, 7]] := rfl
  have hn0_1 : isNormCNF [[9], [2, 3], [2, 8], [3, 5], [5, 7]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 1 true = [[2, 8], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 8], [3, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 false = [[8], [1, 3], [1, 9], [3, 5], [5, 7]] := rfl
  have hn0_2 : isNormCNF [[8], [1, 3], [1, 9], [3, 5], [5, 7]] = true := rfl
  have hr1_2 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 2 true = [[1, 9], [3, 5], [5, 7], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 false = [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [1, 9], [2, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 3 true = [[1, 9], [2, 8], [5, 7], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [2, 8], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 false = [[3], [7], [1, 9], [2, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [1, 9], [2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 5 true = [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[1, 9], [2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 false = [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [1, 9], [2, 8], [8, 9], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 7 true = [[1, 9], [2, 8], [3, 5], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[1, 9], [2, 8], [3, 5], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 false = [[2], [1, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hr1_8 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 8 true = [[1, 9], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hr0_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 false = [[1], [2, 8], [3, 5], [5, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [2, 8], [3, 5], [5, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] 9 true = [[2, 8], [3, 5], [5, 7], [1, 2, 3]] := rfl
  have hn1_9 : isNormCNF [[2, 8], [3, 5], [5, 7], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1191) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1179) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1158) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1158)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1191) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1116) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1172) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1172)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1186) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1191) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1196) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1186) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1186) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1196) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1196)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1198) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1198) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1177) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1206) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1191) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1191)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1198) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1191) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1191)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1198) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1198) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1174) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1157) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1157)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1208 : FcLB (evalCNF [[0, 1, 9], [0, 2, 8], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_840

theorem s_COVER_W5_1209 : FcLB (evalCNF [[3, 5], [0, 1, 9], [0, 2, 8], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1208

theorem s_COVER_W5_1210 : FcLB (evalCNF [[0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_841

theorem s_COVER_W5_1211 : FcLB (evalCNF [[0, 1, 9], [0, 2, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_96

theorem s_COVER_W5_1212 : FcLB (evalCNF [[5, 7], [0, 1, 9], [0, 2, 8], [7, 8, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1211

theorem s_COVER_W5_1213 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 false = [[2], [9], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [9], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 true = [[2, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 false = [[0], [3], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[0], [3], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 true = [[0, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 false = [[2], [5], [0, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 true = [[0, 2], [0, 9], [5, 7], [7, 9]] := rfl
  have hn1_3 : isNormCNF [[0, 2], [0, 9], [5, 7], [7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 false = [[3], [7], [0, 2], [0, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 2], [0, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 true = [[0, 2], [0, 9], [2, 3], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 9], [2, 3], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [0, 2], [2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2], [2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 true = [[0, 2], [0, 9], [2, 3], [3, 5]] := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 false = [[0], [7], [2, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 true = [[0, 2], [2, 3], [3, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [2, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_214 rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_201) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_201)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_208 rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_202) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_202)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_275 rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_263) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_263)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_211 rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_200) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_200)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_217 rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_262) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_204) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_204)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1214 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1213

theorem s_COVER_W5_1215 : FcLB (evalCNF [[1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]]) 8 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_W5_881 s_COVER_W5_849

theorem s_COVER_W5_1216 : FcLB (evalCNF [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1215

theorem s_COVER_W5_1217 : FcLB (evalCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]]) 8 :=
  have hn : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 false = [[2], [9], [3, 5], [5, 7]] := rfl
  have hn0_0 : isNormCNF [[2], [9], [3, 5], [5, 7]] = true := rfl
  have hr1_0 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 0 true = [[2, 3], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 false = [[0], [3], [5, 7], [7, 9]] := rfl
  have hn0_2 : isNormCNF [[0], [3], [5, 7], [7, 9]] = true := rfl
  have hr1_2 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 2 true = [[0, 9], [3, 5], [5, 7], [7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 5], [5, 7], [7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 false = [[2], [5], [0, 9], [7, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [5], [0, 9], [7, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 3 true = [[0, 2], [0, 9], [5, 7], [7, 9]] := rfl
  have hr0_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 false = [[3], [7], [0, 2], [0, 9]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 2], [0, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 5 true = [[0, 2], [0, 9], [2, 3], [7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 2], [0, 9], [2, 3], [7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 false = [[5], [9], [0, 2], [2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2], [2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 7 true = [[0, 2], [0, 9], [2, 3], [3, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 2], [0, 9], [2, 3], [3, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 false = [[0], [7], [2, 3], [3, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [7], [2, 3], [3, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 2], [0, 9], [2, 3], [3, 5], [5, 7], [7, 9]] 9 true = [[0, 2], [2, 3], [3, 5], [5, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 2], [2, 3], [3, 5], [5, 7]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_647 rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_608)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_608) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_611 rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_260) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_644 rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_205) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_205)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_272 rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_261)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_607) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_220 rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_261) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_203)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1218 : FcLB (evalCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1217

theorem s_COVER_W5_1219 : FcLB (evalCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]]) 11 :=
  have hn : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_0 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 0 false = [[1, 9], [2, 8], [3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hr1_0 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 0 true = [[3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[3, 5], [5, 7], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_1 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 1 false = [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_1 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 1 true = [[3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] := rfl
  have hn1_1 : isNormCNF [[3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 2 false = [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 3], [3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr1_2 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 2 true = [[3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 3 false = [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[5], [1, 2], [0, 1, 9], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 3 true = [[5, 7], [0, 1, 9], [0, 2, 8], [7, 8, 9]] := rfl
  have hn1_3 : isNormCNF [[5, 7], [0, 1, 9], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 5 false = [[3], [7], [0, 1, 9], [0, 2, 8]] := rfl
  have hn0_5 : isNormCNF [[3], [7], [0, 1, 9], [0, 2, 8]] = true := rfl
  have hr1_5 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 5 true = [[0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] = true := rfl
  have hr0_7 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 7 false = [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [8, 9], [0, 1, 9], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 7 true = [[3, 5], [0, 1, 9], [0, 2, 8], [1, 2, 3]] := rfl
  have hn1_7 : isNormCNF [[3, 5], [0, 1, 9], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr0_8 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 8 false = [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn0_8 : isNormCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr1_8 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 8 true = [[3, 5], [5, 7], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_8 : isNormCNF [[3, 5], [5, 7], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 9 false = [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [3, 5], [5, 7], [7, 8], [0, 2, 8], [1, 2, 3]] = true := rfl
  have hr1_9 : restrictCNF [[3, 5], [5, 7], [0, 1, 9], [0, 2, 8], [1, 2, 3], [7, 8, 9]] 9 true = [[3, 5], [5, 7], [0, 2, 8], [1, 2, 3]] := rfl
  have hn1_9 : isNormCNF [[3, 5], [5, 7], [0, 2, 8], [1, 2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km3 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km3 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1207)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1207) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1207)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_967)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1212) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km4 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1209) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1214)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1214) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1212) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km4 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1209) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_967)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_967) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_967)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1212) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1212) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1212) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1216) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1212) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1212)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1209) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km3 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km3 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1210) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1210)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1209) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1209)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_127) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1209) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1209)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1218) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054) (fg_km4 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1054)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1220 : FcLB (evalCNF [[0, 9], [0, 2, 8], [7, 8, 9]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_991

theorem s_COVER_W5_1221 : FcLB (evalCNF [[0, 9], [5, 7], [0, 2, 8], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1220

theorem s_COVER_W5_1222 : FcLB (evalCNF [[0, 9], [5, 7], [7, 8, 9], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1221

theorem s_COVER_W5_1223 : FcLB (evalCNF [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_648

theorem s_COVER_W5_1224 : FcLB (evalCNF [[2, 3], [5, 7], [3, 4, 5], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1150

theorem s_COVER_W5_1225 : FcLB (evalCNF [[0, 9], [7, 8, 9], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_992

theorem s_COVER_W5_1226 : FcLB (evalCNF [[0, 9], [2, 3], [7, 8, 9], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1225

theorem s_COVER_W5_1227 : FcLB (evalCNF [[2, 3], [3, 4, 5], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1149

theorem s_COVER_W5_1228 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4, 5], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1227

theorem s_COVER_W5_1229 : FcLB (evalCNF [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_276

theorem s_COVER_W5_1230 : FcLB (evalCNF [[0, 9], [3, 5], [5, 7], [7, 8, 9]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_W5_1231 : FcLB (evalCNF [[0, 9], [5, 7], [3, 4, 5], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1230

theorem s_COVER_W5_1232 : FcLB (evalCNF [[0, 9], [8, 9], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_890

theorem s_COVER_W5_1233 : FcLB (evalCNF [[0, 9], [2, 3], [8, 9], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1232

theorem s_COVER_W5_1234 : FcLB (evalCNF [[5], [0, 9], [2, 3], [8, 9], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1233

theorem s_COVER_W5_1235 : FcLB (evalCNF [[2, 3], [3, 4], [0, 2, 4, 8]]) 6 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1097

theorem s_COVER_W5_1236 : FcLB (evalCNF [[0, 9], [2, 3], [3, 4], [0, 2, 4, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1235

theorem s_COVER_W5_1237 : FcLB (evalCNF [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1236

theorem s_COVER_W5_1238 : FcLB (evalCNF [[2, 3], [5, 7], [3, 4, 5], [7, 8, 9]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1082

theorem s_COVER_W5_1239 : FcLB (evalCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]]) 11 :=
  have hn : isNormCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 0 false = [[9], [2, 3], [5, 7], [2, 4, 8], [3, 4, 5]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 3], [5, 7], [2, 4, 8], [3, 4, 5]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 0 true = [[2, 3], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_0 : isNormCNF [[2, 3], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 2 false = [[3], [0, 9], [5, 7], [0, 4, 8], [7, 8, 9]] := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 2 true = [[0, 9], [5, 7], [3, 4, 5], [7, 8, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [5, 7], [3, 4, 5], [7, 8, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 3 false = [[2], [0, 9], [4, 5], [5, 7], [7, 8, 9]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 9], [4, 5], [5, 7], [7, 8, 9]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 3 true = [[0, 9], [5, 7], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [5, 7], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_4 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 4 false = [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] := rfl
  have hn0_4 : isNormCNF [[0, 9], [2, 3], [3, 5], [5, 7], [0, 2, 8], [7, 8, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 4 true = [[0, 9], [2, 3], [5, 7], [7, 8, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 9], [2, 3], [5, 7], [7, 8, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 5 false = [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4, 8]] := rfl
  have hn0_5 : isNormCNF [[7], [0, 9], [2, 3], [3, 4], [0, 2, 4, 8]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 5 true = [[0, 9], [2, 3], [7, 8, 9], [0, 2, 4, 8]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 3], [7, 8, 9], [0, 2, 4, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 7 false = [[5], [0, 9], [2, 3], [8, 9], [0, 2, 4, 8]] := rfl
  have hn0_7 : isNormCNF [[5], [0, 9], [2, 3], [8, 9], [0, 2, 4, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 7 true = [[0, 9], [2, 3], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 3], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 8 false = [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] := rfl
  have hn0_8 : isNormCNF [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 8 true = [[0, 9], [2, 3], [5, 7], [3, 4, 5]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 9 false = [[0], [2, 3], [5, 7], [7, 8], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[0], [2, 3], [5, 7], [7, 8], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 3], [5, 7], [3, 4, 5], [7, 8, 9], [0, 2, 4, 8]] 9 true = [[2, 3], [5, 7], [3, 4, 5], [0, 2, 4, 8]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [5, 7], [3, 4, 5], [0, 2, 4, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 4, 5, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km6 hn hn1_0 hr1_0 hr1_2 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1231 rfl (le_of_ble rfl) s_COVER_W5_994)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km5 hn hn0_3 hr1_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1238 rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km4 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1237) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1151) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km6 hn hn1_0 hr1_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1083 rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km5 hn hn0_3 hr1_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1231 rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km4 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1237) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km4 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km5 hn hn0_9 hr1_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1231 rfl (le_of_ble rfl) s_COVER_W5_994) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km4 hn hn0_3 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1237) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1226) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1222) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1228) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1222) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1222)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km4 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1222)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1083 rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1222) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1237) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km3 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1229)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km3 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1229) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1228) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1228)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1237) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1237) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1226) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_W5_1228)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1234) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1228) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1223) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1224)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1240 : FcLB (evalCNF [[0, 2, 4], [1, 2, 3], [3, 4, 5]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_520

theorem s_COVER_W5_1241 : FcLB (evalCNF [[5, 7], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1240

theorem s_COVER_W5_1242 : FcLB (evalCNF [[0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_815

theorem s_COVER_W5_1243 : FcLB (evalCNF [[0, 1, 9], [0, 2, 4], [1, 2, 3]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_27

theorem s_COVER_W5_1244 : FcLB (evalCNF [[7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1243

theorem s_COVER_W5_1245 : FcLB (evalCNF [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_808

theorem s_COVER_W5_1246 : FcLB (evalCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]]) 11 :=
  have hn : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_0 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 0 false = [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_0 : isNormCNF [[1, 9], [2, 4], [5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_0 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 0 true = [[5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_0 : isNormCNF [[5, 7], [7, 9], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_1 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 1 false = [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] := rfl
  have hn0_1 : isNormCNF [[0, 9], [2, 3], [5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] = true := rfl
  have hr1_1 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 1 true = [[5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] := rfl
  have hn1_1 : isNormCNF [[5, 7], [7, 9], [0, 2, 4], [3, 4, 5]] = true := rfl
  have hr0_2 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 2 false = [[0, 4], [1, 3], [5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hr1_2 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 2 true = [[5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] := rfl
  have hn1_2 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [3, 4, 5]] = true := rfl
  have hr0_3 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 3 false = [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] := rfl
  have hn0_3 : isNormCNF [[1, 2], [4, 5], [5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] = true := rfl
  have hr1_3 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 3 true = [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] := rfl
  have hn1_3 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4]] = true := rfl
  have hr0_4 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 4 false = [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn0_4 : isNormCNF [[0, 2], [3, 5], [5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr1_4 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 4 true = [[5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] := rfl
  have hn1_4 : isNormCNF [[5, 7], [7, 9], [0, 1, 9], [1, 2, 3]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 5 false = [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn0_5 : isNormCNF [[7], [3, 4], [0, 1, 9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 5 true = [[7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr0_7 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 7 false = [[5], [9], [0, 2, 4], [1, 2, 3]] := rfl
  have hn0_7 : isNormCNF [[5], [9], [0, 2, 4], [1, 2, 3]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 7 true = [[0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_7 : isNormCNF [[0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr0_9 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 9 false = [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn0_9 : isNormCNF [[7], [0, 1], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  have hr1_9 : restrictCNF [[5, 7], [7, 9], [0, 1, 9], [0, 2, 4], [1, 2, 3], [3, 4, 5]] 9 true = [[5, 7], [0, 2, 4], [1, 2, 3], [3, 4, 5]] := rfl
  have hn1_9 : isNormCNF [[5, 7], [0, 2, 4], [1, 2, 3], [3, 4, 5]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km3 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_W5_813)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km4 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km4 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km3 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_813)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_813) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km4 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km4 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_W5_1033)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km4 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km4 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_222) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km4 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km2_d2 hn hn1_1 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_W5_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_1033)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km3 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1033) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_W5_818)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_818) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km4 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km2_d2 hn hn1_3 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_W5_1244)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_613) (fg_km2_d2 hn hn0_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km4 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km2_d2 hn hn1_4 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1244) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_541) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1244) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1244)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1245) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1241) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1242) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_W5_1242)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_W5_1247 : FcLB (evalCNF [[7], [3, 4], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1036

theorem s_COVER_W5_1248 : FcLB (evalCNF [[8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_58

theorem s_COVER_W5_1249 : FcLB (evalCNF [[5], [8, 9], [0, 1, 9], [1, 2, 3], [0, 2, 4, 8]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_W5_1248

end FcKernel.Certs
