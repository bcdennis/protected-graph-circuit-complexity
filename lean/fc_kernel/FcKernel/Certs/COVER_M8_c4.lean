import FcKernel.CertHelpers
import FcKernel.Certs.COVER_M8_c0
import FcKernel.Certs.COVER_M8_c1
import FcKernel.Certs.COVER_M8_c2
import FcKernel.Certs.COVER_M8_c3

namespace FcKernel.Certs

theorem s_COVER_M8_1000 : FcLB (evalCNF [[3, 8], [3, 11], [7, 8], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1001 : FcLB (evalCNF [[3, 8], [7, 8], [6, 7, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_33

theorem s_COVER_M8_1002 : FcLB (evalCNF [[3, 8], [7, 8], [2, 3, 11], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1000 s_COVER_M8_1001

theorem s_COVER_M8_1003 : FcLB (evalCNF [[5], [3, 8], [7, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1002

theorem s_COVER_M8_1004 : FcLB (evalCNF [[3, 8], [3, 11], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1005 : FcLB (evalCNF [[3, 8], [7, 8], [2, 3, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1004

theorem s_COVER_M8_1006 : FcLB (evalCNF [[3, 8], [7, 8], [2, 3, 11], [6, 7, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_135 s_COVER_M8_1005

theorem s_COVER_M8_1007 : FcLB (evalCNF [[3, 8], [5, 6], [7, 8], [2, 3, 11], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1006

theorem s_COVER_M8_1008 : FcLB (evalCNF [[3, 8], [5, 6], [5, 9], [7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1003 s_COVER_M8_1007

theorem s_COVER_M8_1009 : FcLB (evalCNF [[3, 8], [5, 6], [5, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1008

theorem s_COVER_M8_1010 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 7], [0, 9], [5, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [5, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_993 rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_266 rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_260) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_263 rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_259) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_259)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_266 rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_256) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_994 rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_257) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1011 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1010

theorem s_COVER_M8_1012 : FcLB (evalCNF [[0, 7], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1011

theorem s_COVER_M8_1013 : FcLB (evalCNF [[5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1012

theorem s_COVER_M8_1014 : FcLB (evalCNF [[3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1013

theorem s_COVER_M8_1015 : FcLB (evalCNF [[1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_963

theorem s_COVER_M8_1016 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1015

theorem s_COVER_M8_1017 : FcLB (evalCNF [[8], [1, 2], [2, 11], [5, 6], [5, 9], [6, 11], [0, 1, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_982

theorem s_COVER_M8_1018 : FcLB (evalCNF [[0, 8], [5, 9], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1019 : FcLB (evalCNF [[0, 8], [1, 2], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1020 : FcLB (evalCNF [[0, 8], [5, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_269

theorem s_COVER_M8_1021 : FcLB (evalCNF [[1], [0, 8], [5, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1020

theorem s_COVER_M8_1022 : FcLB (evalCNF [[0], [1, 2]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_39

theorem s_COVER_M8_1023 : FcLB (evalCNF [[0, 8], [1, 2]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1022

theorem s_COVER_M8_1024 : FcLB (evalCNF [[9], [0, 8], [1, 2]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1023

theorem s_COVER_M8_1025 : FcLB (evalCNF [[1], [9], [0, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_672

theorem s_COVER_M8_1026 : FcLB (evalCNF [[0, 8], [1, 2], [5, 9], [0, 1, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1018 s_COVER_M8_1019 s_COVER_M8_1021 s_COVER_M8_1024 s_COVER_M8_1025

theorem s_COVER_M8_1027 : FcLB (evalCNF [[6], [0, 8], [1, 2], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1026

theorem s_COVER_M8_1028 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [5, 9], [0, 1, 9]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1026

theorem s_COVER_M8_1029 : FcLB (evalCNF [[0, 8], [1, 2], [5, 6], [5, 9], [6, 11], [0, 1, 9]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1027 s_COVER_M8_1028

theorem s_COVER_M8_1030 : FcLB (evalCNF [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1017 s_COVER_M8_1029

theorem s_COVER_M8_1031 : FcLB (evalCNF [[5, 6], [6, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1032 : FcLB (evalCNF [[9], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1031

theorem s_COVER_M8_1033 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9], [6, 7], [7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1032 s_COVER_M8_473

theorem s_COVER_M8_1034 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1033

theorem s_COVER_M8_1035 : FcLB (evalCNF [[3, 8], [6, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1036 : FcLB (evalCNF [[2], [3, 8], [6, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1035

theorem s_COVER_M8_1037 : FcLB (evalCNF [[1, 2], [2, 3], [3, 8], [6, 7], [7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1036 s_COVER_M8_352

theorem s_COVER_M8_1038 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1037

theorem s_COVER_M8_1039 : FcLB (evalCNF [[8], [5, 6], [5, 9], [6, 7]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_260

theorem s_COVER_M8_1040 : FcLB (evalCNF [[5, 6], [5, 9], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1041 : FcLB (evalCNF [[3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1039 s_COVER_M8_1040

theorem s_COVER_M8_1042 : FcLB (evalCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1041

theorem s_COVER_M8_1043 : FcLB (evalCNF [[1], [5, 6], [5, 9], [6, 7]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_532

theorem s_COVER_M8_1044 : FcLB (evalCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1043 s_COVER_M8_480

theorem s_COVER_M8_1045 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1044

theorem s_COVER_M8_1046 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1047 : FcLB (evalCNF [[2], [1, 9], [5, 6], [5, 9]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1046

theorem s_COVER_M8_1048 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1047 s_COVER_M8_628

theorem s_COVER_M8_1049 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1048

theorem s_COVER_M8_1050 : FcLB (evalCNF [[5, 6], [6, 7], [7, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1051 : FcLB (evalCNF [[3], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1050

theorem s_COVER_M8_1052 : FcLB (evalCNF [[3, 8], [5, 6], [6, 7], [7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1053 : FcLB (evalCNF [[2, 3], [3, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1051 s_COVER_M8_1052

theorem s_COVER_M8_1054 : FcLB (evalCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1053

theorem s_COVER_M8_1055 : FcLB (evalCNF [[8], [1, 9], [5, 6], [5, 9], [6, 7]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_570

theorem s_COVER_M8_1056 : FcLB (evalCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1055

theorem s_COVER_M8_1057 : FcLB (evalCNF [[8], [1, 2], [1, 9], [2, 3], [5, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_565

theorem s_COVER_M8_1058 : FcLB (evalCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1057

theorem s_COVER_M8_1059 : FcLB (evalCNF [[3], [1, 2], [1, 9], [5, 6], [5, 9]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_628

theorem s_COVER_M8_1060 : FcLB (evalCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1059

theorem s_COVER_M8_1061 : FcLB (evalCNF [[2], [3, 8], [5, 6], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1052

theorem s_COVER_M8_1062 : FcLB (evalCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1061

theorem s_COVER_M8_1063 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1062 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_475 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_475 rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_572)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1056 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_580 rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1038)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_472 rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_567)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1058 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1064 : FcLB (evalCNF [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1063

theorem s_COVER_M8_1065 : FcLB (evalCNF [[0, 7], [1, 2], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_997

theorem s_COVER_M8_1066 : FcLB (evalCNF [[3], [0, 7], [1, 2], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1065

theorem s_COVER_M8_1067 : FcLB (evalCNF [[5, 6]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_289

theorem s_COVER_M8_1068 : FcLB (evalCNF [[7], [5, 6]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1067

theorem s_COVER_M8_1069 : FcLB (evalCNF [[7], [9], [5, 6]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1068

theorem s_COVER_M8_1070 : FcLB (evalCNF [[0], [5], [6, 7]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_521

theorem s_COVER_M8_1071 : FcLB (evalCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]]) 7 :=
  have hn : isNormCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 false = [[7], [9], [5, 6]] := rfl
  have hn0_0 : isNormCNF [[7], [9], [5, 6]] = true := rfl
  have hr1_0 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 0 true = [[5, 6], [5, 9], [6, 7]] := rfl
  have hn1_0 : isNormCNF [[5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 false = [[6], [9], [0, 7]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [0, 7]] = true := rfl
  have hr1_5 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 5 true = [[0, 7], [0, 9], [6, 7]] := rfl
  have hn1_5 : isNormCNF [[0, 7], [0, 9], [6, 7]] = true := rfl
  have hr0_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 false = [[5], [7], [0, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [0, 9]] = true := rfl
  have hr1_6 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 6 true = [[0, 7], [0, 9], [5, 9]] := rfl
  have hr0_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 false = [[0], [6], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[0], [6], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 7 true = [[0, 9], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [5, 6], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 false = [[0], [5], [6, 7]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [6, 7]] = true := rfl
  have hr1_9 : restrictCNF [[0, 7], [0, 9], [5, 6], [5, 9], [6, 7]] 9 true = [[0, 7], [5, 6], [6, 7]] := rfl
  have hn1_9 : isNormCNF [[0, 7], [5, 6], [6, 7]] = true := rfl
  cnf_first_gate (vs := [0, 5, 6, 7, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1069 rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_532)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1069 rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_532)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1069 rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_532) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_532)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_990 rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_986)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_989 rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_987)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1070 rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_985) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_988)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1072 : FcLB (evalCNF [[0, 9], [5, 6], [5, 9], [6, 7], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1071

theorem s_COVER_M8_1073 : FcLB (evalCNF [[0, 9], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1072

theorem s_COVER_M8_1074 : FcLB (evalCNF [[0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1073

theorem s_COVER_M8_1075 : FcLB (evalCNF [[2], [0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1074

theorem s_COVER_M8_1076 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [3, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_412 rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1077 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 8], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1076

theorem s_COVER_M8_1078 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1077

theorem s_COVER_M8_1079 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_129 s_COVER_M8_1078

theorem s_COVER_M8_1080 : FcLB (evalCNF [[5], [0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1079

theorem s_COVER_M8_1081 : FcLB (evalCNF [[2], [0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1074

theorem s_COVER_M8_1082 : FcLB (evalCNF [[3], [5, 6], [5, 9], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1040

theorem s_COVER_M8_1083 : FcLB (evalCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1082

theorem s_COVER_M8_1084 : FcLB (evalCNF [[7], [1, 2], [1, 9], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_432

theorem s_COVER_M8_1085 : FcLB (evalCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1084

theorem s_COVER_M8_1086 : FcLB (evalCNF [[1], [2, 3], [3, 8], [6, 7], [7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_352

theorem s_COVER_M8_1087 : FcLB (evalCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1086

theorem s_COVER_M8_1088 : FcLB (evalCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]]) 11 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 false = [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 1 true = [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 false = [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 2 true = [[1, 9], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hr0_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 false = [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [1, 9], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 3 true = [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9], [6, 7], [7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 false = [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 3], [3, 8], [7, 8]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 5 true = [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 false = [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[5], [7], [1, 2], [1, 9], [2, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 6 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 9], [7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 false = [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [1, 2], [1, 9], [2, 3], [5, 9]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 7 true = [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 false = [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [7], [1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 8 true = [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [1, 9], [2, 3], [5, 6], [5, 9], [6, 7]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 false = [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 3], [3, 8], [6, 7], [7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [7, 8]] 9 true = [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [6, 7], [7, 8]] = true := rfl
  cnf_first_gate (vs := [1, 2, 3, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_578 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_578 rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1042)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1042) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1083 rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_463) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_463)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_3 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_482 rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1034)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1034) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_576 rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn0_5 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_5 hr0_5 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1038) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1085 rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_458)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_458) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1060 rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1045)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1049) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1087 rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1045) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1054)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1089 : FcLB (evalCNF [[1, 2], [1, 9], [3, 8], [5, 6], [5, 9], [7, 8], [2, 3, 11], [6, 7, 11]]) 12 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1088

theorem s_COVER_M8_1090 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1091 : FcLB (evalCNF [[1, 9], [5, 6], [5, 9], [6, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1092 : FcLB (evalCNF [[1, 2], [2, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_1093 : FcLB (evalCNF [[9], [1, 2], [2, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1092

theorem s_COVER_M8_1094 : FcLB (evalCNF [[6], [9], [1, 2], [2, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1093

theorem s_COVER_M8_1095 : FcLB (evalCNF [[5, 6], [5, 9]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_1096 : FcLB (evalCNF [[11], [5, 6], [5, 9]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1095

theorem s_COVER_M8_1097 : FcLB (evalCNF [[1], [11], [5, 6], [5, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1096

theorem s_COVER_M8_1098 : FcLB (evalCNF [[2, 11], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_M8_1099 : FcLB (evalCNF [[5], [2, 11], [6, 11]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1098

theorem s_COVER_M8_1100 : FcLB (evalCNF [[1], [5], [2, 11], [6, 11]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1099

theorem s_COVER_M8_1101 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_2 : isNormCNF [[1, 9], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_971 rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_980 rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1100 rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_980 rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_980 rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1102 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 7, 11]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1101

theorem s_COVER_M8_1103 : FcLB (evalCNF [[1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1102

theorem s_COVER_M8_1104 : FcLB (evalCNF [[8], [1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1103

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1105 : FcLB (evalCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 14 :=
  have hn : isNormCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_0 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 0 false = [[1, 2], [1, 9], [3, 8], [5, 6], [5, 9], [7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hr1_0 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 0 true = [[1, 2], [3, 8], [5, 6], [5, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hr0_1 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 1 false = [[2], [0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [0, 9], [3, 8], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 1 true = [[3, 8], [5, 6], [5, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [5, 6], [5, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 2 false = [[1], [3, 8], [3, 11], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 8], [3, 11], [5, 6], [5, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 2 true = [[3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_2 : isNormCNF [[3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_3 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 3 false = [[8], [1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [1, 2], [2, 11], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 3 true = [[1, 2], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] := rfl
  have hn1_3 : isNormCNF [[1, 2], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [6, 7, 11]] = true := rfl
  have hr0_5 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 5 false = [[6], [9], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 5 true = [[1, 2], [3, 8], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [3, 8], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 6 false = [[5], [1, 2], [3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_6 : isNormCNF [[5], [1, 2], [3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 6 true = [[1, 2], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [3, 8], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 7 false = [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_7 : isNormCNF [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_7 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 7 true = [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 8 false = [[3], [0, 7], [1, 2], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [1, 2], [5, 6], [5, 9], [0, 1, 9], [6, 7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 8 true = [[1, 2], [5, 6], [5, 9], [0, 1, 9], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_8 : isNormCNF [[1, 2], [5, 6], [5, 9], [0, 1, 9], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 9 false = [[5], [0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [1, 2], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 9 true = [[1, 2], [3, 8], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [3, 8], [5, 6], [0, 7, 8], [2, 3, 11], [6, 7, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 11 false = [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] := rfl
  have hn0_11 : isNormCNF [[1, 2], [2, 3], [3, 8], [5, 6], [5, 9], [6, 7], [0, 1, 9], [0, 7, 8]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]] 11 true = [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [3, 8], [5, 6], [5, 9], [0, 1, 9], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 7, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1089) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_816) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_816)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1009) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1009)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1009) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1009) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1009)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1075) (fg_km2_d2 hn hn1_1 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1009)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1009) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1009)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1081) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1009) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1009)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_965) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1014) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_965)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1014) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1014)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_779) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1014)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1104) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_999) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_999)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_944) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_965) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_965)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_965)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_965)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_944)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_254) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_944)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_984)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1030)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1066) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1064) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_984)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1080) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1016) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1016)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1106 : FcLB (evalCNF [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_658

theorem s_COVER_M8_1107 : FcLB (evalCNF [[0, 8], [1, 2], [3, 8], [0, 1, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_941

theorem s_COVER_M8_1108 : FcLB (evalCNF [[0, 8], [3, 8], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1107

theorem s_COVER_M8_1109 : FcLB (evalCNF [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1108

theorem s_COVER_M8_1110 : FcLB (evalCNF [[0, 8], [1, 10], [5, 9], [0, 1, 9], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_765 s_COVER_M8_771

theorem s_COVER_M8_1111 : FcLB (evalCNF [[0, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1110

theorem s_COVER_M8_1112 : FcLB (evalCNF [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1111

theorem s_COVER_M8_1113 : FcLB (evalCNF [[0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_888

theorem s_COVER_M8_1114 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_929

theorem s_COVER_M8_1115 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1116 : FcLB (evalCNF [[11], [0, 8], [0, 9], [3, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1115

theorem s_COVER_M8_1117 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1118 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11], [6, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1116 s_COVER_M8_1117

theorem s_COVER_M8_1119 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1118

theorem s_COVER_M8_1120 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1119

theorem s_COVER_M8_1121 : FcLB (evalCNF [[2, 10], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1122 : FcLB (evalCNF [[3], [2, 10], [6, 10], [6, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1121

theorem s_COVER_M8_1123 : FcLB (evalCNF [[2, 10], [6, 10], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1124 : FcLB (evalCNF [[2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1122 s_COVER_M8_1123

theorem s_COVER_M8_1125 : FcLB (evalCNF [[3, 8], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1126 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1127 : FcLB (evalCNF [[3, 8], [6, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_903

theorem s_COVER_M8_1128 : FcLB (evalCNF [[2], [3, 8], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1127

theorem s_COVER_M8_1129 : FcLB (evalCNF [[11], [2, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_282

theorem s_COVER_M8_1130 : FcLB (evalCNF [[2, 10], [6, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1129

theorem s_COVER_M8_1131 : FcLB (evalCNF [[3], [2, 10], [6, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1130

theorem s_COVER_M8_1132 : FcLB (evalCNF [[2], [3], [6, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_897

theorem s_COVER_M8_1133 : FcLB (evalCNF [[2, 10], [3, 8], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_1125 s_COVER_M8_1126 s_COVER_M8_1128 s_COVER_M8_1131 s_COVER_M8_1132

theorem s_COVER_M8_1134 : FcLB (evalCNF [[2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1124 s_COVER_M8_1133

theorem s_COVER_M8_1135 : FcLB (evalCNF [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1134

theorem s_COVER_M8_1136 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_929

theorem s_COVER_M8_1137 : FcLB (evalCNF [[0, 8], [0, 9], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1138 : FcLB (evalCNF [[6], [0, 8], [0, 9], [5, 9]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1137

theorem s_COVER_M8_1139 : FcLB (evalCNF [[0, 8], [0, 9], [5, 6], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1140 : FcLB (evalCNF [[0, 8], [0, 9], [5, 6], [5, 9], [6, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1138 s_COVER_M8_1139

theorem s_COVER_M8_1141 : FcLB (evalCNF [[0, 8], [0, 9], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1140

theorem s_COVER_M8_1142 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1141

theorem s_COVER_M8_1143 : FcLB (evalCNF [[0], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1133

theorem s_COVER_M8_1144 : FcLB (evalCNF [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1133

theorem s_COVER_M8_1145 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1143 s_COVER_M8_1144

theorem s_COVER_M8_1146 : FcLB (evalCNF [[10], [0, 8], [0, 9], [5, 9]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1137

theorem s_COVER_M8_1147 : FcLB (evalCNF [[0, 8], [0, 9], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1148 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1146 s_COVER_M8_1147

theorem s_COVER_M8_1149 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [5, 9], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1148

theorem s_COVER_M8_1150 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1149

theorem s_COVER_M8_1151 : FcLB (evalCNF [[0], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_928

theorem s_COVER_M8_1152 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_928

theorem s_COVER_M8_1153 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1151 s_COVER_M8_1152

theorem s_COVER_M8_1154 : FcLB (evalCNF [[0, 8], [0, 9], [5, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1155 : FcLB (evalCNF [[3], [0, 8], [0, 9], [5, 9]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1154

theorem s_COVER_M8_1156 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1157 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11], [5, 9]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1155 s_COVER_M8_1156

theorem s_COVER_M8_1158 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1157

theorem s_COVER_M8_1159 : FcLB (evalCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1158

theorem s_COVER_M8_1160 : FcLB (evalCNF [[3], [6, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_652

theorem s_COVER_M8_1161 : FcLB (evalCNF [[3, 8], [6, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1160

theorem s_COVER_M8_1162 : FcLB (evalCNF [[2], [3, 8], [6, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1161

theorem s_COVER_M8_1163 : FcLB (evalCNF [[2, 10], [3, 8], [6, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_202 s_COVER_M8_896 s_COVER_M8_205 s_COVER_M8_1162 s_COVER_M8_51

theorem s_COVER_M8_1164 : FcLB (evalCNF [[5], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1163

theorem s_COVER_M8_1165 : FcLB (evalCNF [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1164

theorem s_COVER_M8_1166 : FcLB (evalCNF [[0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_877

theorem s_COVER_M8_1167 : FcLB (evalCNF [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1166

theorem s_COVER_M8_1168 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1169 : FcLB (evalCNF [[5], [0, 8], [0, 9], [3, 8]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1168

theorem s_COVER_M8_1170 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1171 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 6], [5, 9]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1169 s_COVER_M8_1170

theorem s_COVER_M8_1172 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1171

theorem s_COVER_M8_1173 : FcLB (evalCNF [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1172

theorem s_COVER_M8_1174 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [3, 8], [5, 9]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1155 s_COVER_M8_1156

theorem s_COVER_M8_1175 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1174

theorem s_COVER_M8_1176 : FcLB (evalCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1175

theorem s_COVER_M8_1177 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_854

theorem s_COVER_M8_1178 : FcLB (evalCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1177

theorem s_COVER_M8_1179 : FcLB (evalCNF [[3], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_863

theorem s_COVER_M8_1180 : FcLB (evalCNF [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1179

theorem s_COVER_M8_1181 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_919 s_COVER_M8_856

theorem s_COVER_M8_1182 : FcLB (evalCNF [[9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1181

theorem s_COVER_M8_1183 : FcLB (evalCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1182

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1184 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 12 :=
  have hn : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 0 false = [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 0 true = [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 2 false = [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 8], [0, 9], [3, 8], [3, 11], [5, 9], [6, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 2 true = [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 3 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 3 true = [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 5 false = [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 5 true = [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_6 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 6 true = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 8 false = [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 8 true = [[0, 9], [2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 9 false = [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]] := rfl
  have hr1_9 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 9 true = [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hr0_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 10 false = [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]] := rfl
  have hn0_10 : isNormCNF [[2], [0, 8], [0, 9], [3, 8], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 10 true = [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [0, 9], [3, 8], [5, 9], [6, 11], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] 11 true = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1183) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1114) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1114)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1159) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1142) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1142)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1178) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1153) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1153)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1167) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1145) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1145)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1176) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1150)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1180) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1136) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1136)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1165) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1135) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1135)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1173) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1120) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1120)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1185 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [2, 3], [3, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [3, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_491 rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_444)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_444) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_936 rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_935)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_935) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_939 rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_405)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_405) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_492 rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_375) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_378)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1186 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [3, 8], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1185

theorem s_COVER_M8_1187 : FcLB (evalCNF [[0, 8], [1, 2], [3, 8], [0, 1, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1186

theorem s_COVER_M8_1188 : FcLB (evalCNF [[0, 8], [3, 8], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1187

theorem s_COVER_M8_1189 : FcLB (evalCNF [[0, 8], [3, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1188

theorem s_COVER_M8_1190 : FcLB (evalCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]]) 8 :=
  have hn : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 false = [[2], [9], [5, 6], [6, 11]] := rfl
  have hn0_1 : isNormCNF [[2], [9], [5, 6], [6, 11]] = true := rfl
  have hr1_1 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 1 true = [[2, 11], [5, 6], [5, 9], [6, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 11], [5, 6], [5, 9], [6, 11]] = true := rfl
  have hr0_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 false = [[1], [11], [5, 6], [5, 9]] := rfl
  have hn0_2 : isNormCNF [[1], [11], [5, 6], [5, 9]] = true := rfl
  have hr1_2 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 2 true = [[1, 9], [5, 6], [5, 9], [6, 11]] := rfl
  have hr0_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 false = [[6], [9], [1, 2], [2, 11]] := rfl
  have hn0_5 : isNormCNF [[6], [9], [1, 2], [2, 11]] = true := rfl
  have hr1_5 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 5 true = [[1, 2], [1, 9], [2, 11], [6, 11]] := rfl
  have hn1_5 : isNormCNF [[1, 2], [1, 9], [2, 11], [6, 11]] = true := rfl
  have hr0_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 false = [[5], [11], [1, 2], [1, 9]] := rfl
  have hn0_6 : isNormCNF [[5], [11], [1, 2], [1, 9]] = true := rfl
  have hr1_6 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 6 true = [[1, 2], [1, 9], [2, 11], [5, 9]] := rfl
  have hn1_6 : isNormCNF [[1, 2], [1, 9], [2, 11], [5, 9]] = true := rfl
  have hr0_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 false = [[1], [5], [2, 11], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[1], [5], [2, 11], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 9 true = [[1, 2], [2, 11], [5, 6], [6, 11]] := rfl
  have hn1_9 : isNormCNF [[1, 2], [2, 11], [5, 6], [6, 11]] = true := rfl
  have hr0_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 false = [[2], [6], [1, 9], [5, 9]] := rfl
  have hn0_11 : isNormCNF [[2], [6], [1, 9], [5, 9]] = true := rfl
  have hr1_11 : restrictCNF [[1, 2], [1, 9], [2, 11], [5, 6], [5, 9], [6, 11]] 11 true = [[1, 2], [1, 9], [5, 6], [5, 9]] := rfl
  have hn1_11 : isNormCNF [[1, 2], [1, 9], [5, 6], [5, 9]] = true := rfl
  cnf_first_gate (vs := [1, 2, 5, 6, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_2 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_5 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1100 rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_980 rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_966) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_5 hr0_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1097 rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1091) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1091)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1094 rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1090) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1090)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1100 rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_968)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_977 rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_967)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1100 rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_437) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_968) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_968)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1191 : FcLB (evalCNF [[1, 9], [2, 11], [5, 9], [6, 11], [1, 2, 10], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1190

theorem s_COVER_M8_1192 : FcLB (evalCNF [[1, 9], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1191

theorem s_COVER_M8_1193 : FcLB (evalCNF [[8], [1, 9], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1192

theorem s_COVER_M8_1194 : FcLB (evalCNF [[8], [2, 11], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_649

theorem s_COVER_M8_1195 : FcLB (evalCNF [[2, 11], [6, 10], [6, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1196 : FcLB (evalCNF [[6, 10], [6, 11], [2, 3, 11]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1195

theorem s_COVER_M8_1197 : FcLB (evalCNF [[6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_876 s_COVER_M8_1196

theorem s_COVER_M8_1198 : FcLB (evalCNF [[8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1197

theorem s_COVER_M8_1199 : FcLB (evalCNF [[2, 11], [6, 10], [6, 11], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1200 : FcLB (evalCNF [[6, 10], [6, 11], [1, 2, 10]]) 5 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1121

theorem s_COVER_M8_1201 : FcLB (evalCNF [[6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1199 s_COVER_M8_1200

theorem s_COVER_M8_1202 : FcLB (evalCNF [[3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1201

theorem s_COVER_M8_1203 : FcLB (evalCNF [[0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1198 s_COVER_M8_1202

theorem s_COVER_M8_1204 : FcLB (evalCNF [[9], [0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1203

theorem s_COVER_M8_1205 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]]) 7 :=
  have hn : isNormCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 false = [[1], [8], [2, 3]] := rfl
  have hn0_0 : isNormCNF [[1], [8], [2, 3]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 0 true = [[1, 2], [2, 3], [3, 8]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [2, 3], [3, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 false = [[0], [2], [3, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 1 true = [[0, 8], [2, 3], [3, 8]] := rfl
  have hr0_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 false = [[1], [3], [0, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3], [0, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 2 true = [[0, 1], [0, 8], [3, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 8], [3, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 false = [[2], [8], [0, 1]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [0, 1]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 3 true = [[0, 1], [0, 8], [1, 2]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 8], [1, 2]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 false = [[0], [3], [1, 2]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [1, 2]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 8], [1, 2], [2, 3], [3, 8]] 8 true = [[0, 1], [1, 2], [2, 3]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [1, 2], [2, 3]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 8]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_387 rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_374)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_386 rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_376)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_412 rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_386 rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_376) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_376)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_2 hr0_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_387 rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_374)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_387 rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_374)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_387 rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_374) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_374)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_412 rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_403)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_2 hr0_2 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_409 rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_377) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_412 rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_404) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_403) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_403)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_COVER_M8_1206 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [3, 8], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1205

theorem s_COVER_M8_1207 : FcLB (evalCNF [[0, 1], [0, 8], [3, 8], [1, 2, 10], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1206

theorem s_COVER_M8_1208 : FcLB (evalCNF [[0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1207

theorem s_COVER_M8_1209 : FcLB (evalCNF [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1208

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_1210 : FcLB (evalCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]]) 14 :=
  have hn : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 0 false = [[8], [1, 9], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_0 : isNormCNF [[8], [1, 9], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 0 true = [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_0 : isNormCNF [[3, 8], [5, 9], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 1 false = [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn0_1 : isNormCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 1 true = [[0, 8], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 2 false = [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn0_2 : isNormCNF [[0, 8], [1, 10], [3, 8], [3, 11], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 2 true = [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [5, 6, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 3 false = [[8], [2, 11], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_3 : isNormCNF [[8], [2, 11], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 3 true = [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 5 false = [[9], [0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [0, 8], [3, 8], [6, 10], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 5 true = [[0, 8], [3, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 8], [3, 8], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 6 false = [[11], [0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]] := rfl
  have hr1_6 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 6 true = [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [2, 3, 11]] := rfl
  have hr0_8 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 8 false = [[0], [3], [5, 9], [6, 11], [1, 2, 10], [5, 6, 10]] := rfl
  have hn0_8 : isNormCNF [[0], [3], [5, 9], [6, 11], [1, 2, 10], [5, 6, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 8 true = [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_8 : isNormCNF [[5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 9 false = [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[5], [0, 1], [0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 9 true = [[0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 8], [3, 8], [6, 11], [1, 2, 10], [2, 3, 11], [5, 6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 10 false = [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [1, 2], [3, 8], [5, 6], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 10 true = [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [2, 3, 11]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 11 false = [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]] := rfl
  have hn0_11 : isNormCNF [[6], [0, 8], [2, 3], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [3, 8], [5, 9], [6, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11], [5, 6, 10]] 11 true = [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [3, 8], [5, 9], [0, 1, 9], [1, 2, 10], [5, 6, 10]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_916)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_916)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1193) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_916) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_916)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km3 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km3 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km3 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1184)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1184) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_1106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_2 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km4 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_2 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_776) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km4 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1106) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1194) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1204) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1189) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1189)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_215) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1109) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1109)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km3 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_659) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_659)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1209) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1113) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1113)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1030) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_538) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_1112)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_1211 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_621

theorem s_COVER_M8_1212 : FcLB (evalCNF [[0, 9], [5, 9], [6, 7], [0, 7, 8], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_275

theorem s_COVER_M8_1213 : FcLB (evalCNF [[0, 9], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1212

theorem s_COVER_M8_1214 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [0, 7, 8], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1213

theorem s_COVER_M8_1215 : FcLB (evalCNF [[0, 9], [3, 8], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_151

theorem s_COVER_M8_1216 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [0, 7, 8], [2, 3, 11], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1215

theorem s_COVER_M8_1217 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [2, 3, 11], [5, 6, 10], [6, 7, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_930

theorem s_COVER_M8_1218 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_887

theorem s_COVER_M8_1219 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_864

theorem s_COVER_M8_1220 : FcLB (evalCNF [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11], [5, 6, 10]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_887

theorem s_COVER_M8_1221 : FcLB (evalCNF [[2], [0, 8], [0, 9], [3, 8]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1115

theorem s_COVER_M8_1222 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1223 : FcLB (evalCNF [[0, 8], [0, 9], [2, 3], [2, 10], [3, 8]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1221 s_COVER_M8_1222

theorem s_COVER_M8_1224 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1223

theorem s_COVER_M8_1225 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1224

theorem s_COVER_M8_1226 : FcLB (evalCNF [[0], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_863

theorem s_COVER_M8_1227 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_863

theorem s_COVER_M8_1228 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1226 s_COVER_M8_1227

theorem s_COVER_M8_1229 : FcLB (evalCNF [[0], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_886

theorem s_COVER_M8_1230 : FcLB (evalCNF [[0, 8], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_886

theorem s_COVER_M8_1231 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1229 s_COVER_M8_1230

theorem s_COVER_M8_1232 : FcLB (evalCNF [[0, 8], [0, 9], [3, 8], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_1169 s_COVER_M8_1170

theorem s_COVER_M8_1233 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1232

theorem s_COVER_M8_1234 : FcLB (evalCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1233

theorem s_COVER_M8_1235 : FcLB (evalCNF [[5], [2, 10]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_15

theorem s_COVER_M8_1236 : FcLB (evalCNF [[2, 10], [5, 9]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1235

theorem s_COVER_M8_1237 : FcLB (evalCNF [[6], [2, 10], [5, 9]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1236

theorem s_COVER_M8_1238 : FcLB (evalCNF [[2, 10], [5, 9], [6, 11], [5, 6, 10]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_716 s_COVER_M8_821 s_COVER_M8_719 s_COVER_M8_1237 s_COVER_M8_528

theorem s_COVER_M8_1239 : FcLB (evalCNF [[3], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1238

theorem s_COVER_M8_1240 : FcLB (evalCNF [[0], [3], [2, 10], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1239

theorem s_COVER_M8_1241 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_920

theorem s_COVER_M8_1242 : FcLB (evalCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [6, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1241

theorem s_COVER_M8_1243 : FcLB (evalCNF [[0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1124

theorem s_COVER_M8_1244 : FcLB (evalCNF [[9], [0, 8], [2, 10], [3, 8], [6, 10], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1243

theorem s_COVER_M8_1245 : FcLB (evalCNF [[5], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1133

theorem s_COVER_M8_1246 : FcLB (evalCNF [[0], [5], [2, 10], [3, 8], [6, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1245

theorem s_COVER_M8_1247 : FcLB (evalCNF [[2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_876 s_COVER_M8_1126

theorem s_COVER_M8_1248 : FcLB (evalCNF [[8], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1247

theorem s_COVER_M8_1249 : FcLB (evalCNF [[8], [9], [2, 10], [6, 11], [2, 3, 11], [5, 6, 10]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1248

end FcKernel.Certs
