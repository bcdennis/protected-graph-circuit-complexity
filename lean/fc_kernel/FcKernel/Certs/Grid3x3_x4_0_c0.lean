import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Grid3x3_x4_0_0 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_1 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_2 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_3 : FcLB (evalCNF [[8, 11], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_4 : FcLB (evalCNF [[9, 14], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_5 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_6 : FcLB (evalCNF [[8, 9], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_7 : FcLB (evalCNF [[14], [8, 9], [8, 11]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_6

theorem s_Grid3x3_x4_0_8 : FcLB (evalCNF [[14], [16], [8, 9], [8, 11]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_7

theorem s_Grid3x3_x4_0_9 : FcLB (evalCNF [[9, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_10 : FcLB (evalCNF [[8], [9, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_9

theorem s_Grid3x3_x4_0_11 : FcLB (evalCNF [[8], [16], [9, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_10

theorem s_Grid3x3_x4_0_12 : FcLB (evalCNF [[8, 11], [11, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_13 : FcLB (evalCNF [[18], [8, 11], [11, 16]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_12

theorem s_Grid3x3_x4_0_14 : FcLB (evalCNF [[9], [18], [8, 11], [11, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_13

theorem s_Grid3x3_x4_0_15 : FcLB (evalCNF [[14, 18], [16, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_16 : FcLB (evalCNF [[11], [14, 18], [16, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_15

theorem s_Grid3x3_x4_0_17 : FcLB (evalCNF [[9], [11], [14, 18], [16, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_16

theorem s_Grid3x3_x4_0_18 : FcLB (evalCNF [[11, 16], [16, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_19 : FcLB (evalCNF [[14], [11, 16], [16, 18]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_18

theorem s_Grid3x3_x4_0_20 : FcLB (evalCNF [[8], [14], [11, 16], [16, 18]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_19

theorem s_Grid3x3_x4_0_21 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 false = [[9], [11], [14, 18], [16, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [16, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 true = [[9, 14], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 false = [[8], [14], [11, 16], [16, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [11, 16], [16, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 true = [[8, 11], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 false = [[8], [16], [9, 14], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[8], [16], [9, 14], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 true = [[8, 9], [9, 14], [14, 18], [16, 18]] := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 false = [[9], [18], [8, 11], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 11], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 true = [[8, 9], [8, 11], [11, 16], [16, 18]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 11], [11, 16], [16, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 false = [[11], [18], [8, 9], [9, 14]] := rfl
  have hn0_16 : isNormCNF [[11], [18], [8, 9], [9, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 true = [[8, 9], [8, 11], [9, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 11], [9, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 false = [[14], [16], [8, 9], [8, 11]] := rfl
  have hn0_18 : isNormCNF [[14], [16], [8, 9], [8, 11]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 true = [[8, 9], [8, 11], [9, 14], [11, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_17 rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_8 rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_4) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_20 rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_8 rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_3) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_11 rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_8 rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_5) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_2)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_22 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_21

theorem s_Grid3x3_x4_0_23 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_22

theorem s_Grid3x3_x4_0_24 : FcLB (evalCNF [[11, 16], [14, 18], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_25 : FcLB (evalCNF [[11, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_26 : FcLB (evalCNF [[18]]) 0 :=
  cnf_triv [[18]]

theorem s_Grid3x3_x4_0_27 : FcLB (evalCNF [[14, 18]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_26

theorem s_Grid3x3_x4_0_28 : FcLB (evalCNF [[16], [14, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_27

theorem s_Grid3x3_x4_0_29 : FcLB (evalCNF [[11, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_28

theorem s_Grid3x3_x4_0_30 : FcLB (evalCNF [[19], [11, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_29

theorem s_Grid3x3_x4_0_31 : FcLB (evalCNF [[17]]) 0 :=
  cnf_triv [[17]]

theorem s_Grid3x3_x4_0_32 : FcLB (evalCNF [[17, 19]]) 1 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_31

theorem s_Grid3x3_x4_0_33 : FcLB (evalCNF [[16], [17, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_32

theorem s_Grid3x3_x4_0_34 : FcLB (evalCNF [[11, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_33

theorem s_Grid3x3_x4_0_35 : FcLB (evalCNF [[18], [11, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_34

theorem s_Grid3x3_x4_0_36 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_Grid3x3_x4_0_37 : FcLB (evalCNF [[11, 16]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_36

theorem s_Grid3x3_x4_0_38 : FcLB (evalCNF [[18], [11, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_37

theorem s_Grid3x3_x4_0_39 : FcLB (evalCNF [[18], [19], [11, 16]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_38

theorem s_Grid3x3_x4_0_40 : FcLB (evalCNF [[11, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_24 s_Grid3x3_x4_0_25 s_Grid3x3_x4_0_30 s_Grid3x3_x4_0_35 s_Grid3x3_x4_0_39

theorem s_Grid3x3_x4_0_41 : FcLB (evalCNF [[9], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_40

theorem s_Grid3x3_x4_0_42 : FcLB (evalCNF [[9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_40

theorem s_Grid3x3_x4_0_43 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_41 s_Grid3x3_x4_0_42

theorem s_Grid3x3_x4_0_44 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_23 s_Grid3x3_x4_0_43

theorem s_Grid3x3_x4_0_45 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_44

theorem s_Grid3x3_x4_0_46 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_47 : FcLB (evalCNF [[12], [15, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_46

theorem s_Grid3x3_x4_0_48 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_49 : FcLB (evalCNF [[10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_47 s_Grid3x3_x4_0_48

theorem s_Grid3x3_x4_0_50 : FcLB (evalCNF [[10, 12], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_51 : FcLB (evalCNF [[15, 16], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_52 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Grid3x3_x4_0_53 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_52

theorem s_Grid3x3_x4_0_54 : FcLB (evalCNF [[15], [10, 12]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_53

theorem s_Grid3x3_x4_0_55 : FcLB (evalCNF [[10, 12], [15, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_54

theorem s_Grid3x3_x4_0_56 : FcLB (evalCNF [[17], [10, 12], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_55

theorem s_Grid3x3_x4_0_57 : FcLB (evalCNF [[19]]) 0 :=
  cnf_triv [[19]]

theorem s_Grid3x3_x4_0_58 : FcLB (evalCNF [[17, 19]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_57

theorem s_Grid3x3_x4_0_59 : FcLB (evalCNF [[15], [17, 19]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_58

theorem s_Grid3x3_x4_0_60 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_59

theorem s_Grid3x3_x4_0_61 : FcLB (evalCNF [[12], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_60

theorem s_Grid3x3_x4_0_62 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Grid3x3_x4_0_63 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_62

theorem s_Grid3x3_x4_0_64 : FcLB (evalCNF [[12], [15, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_63

theorem s_Grid3x3_x4_0_65 : FcLB (evalCNF [[12], [17], [15, 16]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_64

theorem s_Grid3x3_x4_0_66 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 19) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_50 s_Grid3x3_x4_0_51 s_Grid3x3_x4_0_56 s_Grid3x3_x4_0_61 s_Grid3x3_x4_0_65

theorem s_Grid3x3_x4_0_67 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_49 s_Grid3x3_x4_0_66

theorem s_Grid3x3_x4_0_68 : FcLB (evalCNF [[14], [10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_67

theorem s_Grid3x3_x4_0_69 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_70 : FcLB (evalCNF [[12], [15, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_69

theorem s_Grid3x3_x4_0_71 : FcLB (evalCNF [[15, 16], [16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_72 : FcLB (evalCNF [[10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_70 s_Grid3x3_x4_0_71

theorem s_Grid3x3_x4_0_73 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_74 : FcLB (evalCNF [[15, 16], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_75 : FcLB (evalCNF [[17], [10, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_53

theorem s_Grid3x3_x4_0_76 : FcLB (evalCNF [[10, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_75

theorem s_Grid3x3_x4_0_77 : FcLB (evalCNF [[15], [10, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_76

theorem s_Grid3x3_x4_0_78 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_36

theorem s_Grid3x3_x4_0_79 : FcLB (evalCNF [[17], [15, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_78

theorem s_Grid3x3_x4_0_80 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_79

theorem s_Grid3x3_x4_0_81 : FcLB (evalCNF [[12], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_80

theorem s_Grid3x3_x4_0_82 : FcLB (evalCNF [[12], [17, 19]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_32

theorem s_Grid3x3_x4_0_83 : FcLB (evalCNF [[12], [15], [17, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_82

theorem s_Grid3x3_x4_0_84 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_73 s_Grid3x3_x4_0_74 s_Grid3x3_x4_0_77 s_Grid3x3_x4_0_81 s_Grid3x3_x4_0_83

theorem s_Grid3x3_x4_0_85 : FcLB (evalCNF [[10, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_72 s_Grid3x3_x4_0_84

theorem s_Grid3x3_x4_0_86 : FcLB (evalCNF [[10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_85

theorem s_Grid3x3_x4_0_87 : FcLB (evalCNF [[9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_68 s_Grid3x3_x4_0_86

theorem s_Grid3x3_x4_0_88 : FcLB (evalCNF [[9, 14], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_87

theorem s_Grid3x3_x4_0_89 : FcLB (evalCNF [[10, 12], [11, 15], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_90 : FcLB (evalCNF [[8], [10, 12], [11, 15], [12, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_89

theorem s_Grid3x3_x4_0_91 : FcLB (evalCNF [[10, 12], [11, 15], [12, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_92 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [12, 15], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_90 s_Grid3x3_x4_0_91

theorem s_Grid3x3_x4_0_93 : FcLB (evalCNF [[8, 9], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_94 : FcLB (evalCNF [[10, 12], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_95 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Grid3x3_x4_0_96 : FcLB (evalCNF [[8, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_95

theorem s_Grid3x3_x4_0_97 : FcLB (evalCNF [[11], [8, 9]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_96

theorem s_Grid3x3_x4_0_98 : FcLB (evalCNF [[8, 9], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_97

theorem s_Grid3x3_x4_0_99 : FcLB (evalCNF [[10], [8, 9], [11, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_98

theorem s_Grid3x3_x4_0_100 : FcLB (evalCNF [[11], [10, 12]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_53

theorem s_Grid3x3_x4_0_101 : FcLB (evalCNF [[10, 12], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_100

theorem s_Grid3x3_x4_0_102 : FcLB (evalCNF [[8], [10, 12], [11, 15]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_101

theorem s_Grid3x3_x4_0_103 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Grid3x3_x4_0_104 : FcLB (evalCNF [[11, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_103

theorem s_Grid3x3_x4_0_105 : FcLB (evalCNF [[8], [11, 15]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_104

theorem s_Grid3x3_x4_0_106 : FcLB (evalCNF [[8], [10], [11, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_105

theorem s_Grid3x3_x4_0_107 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_93 s_Grid3x3_x4_0_94 s_Grid3x3_x4_0_99 s_Grid3x3_x4_0_102 s_Grid3x3_x4_0_106

theorem s_Grid3x3_x4_0_108 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_92 s_Grid3x3_x4_0_107

theorem s_Grid3x3_x4_0_109 : FcLB (evalCNF [[14], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_108

theorem s_Grid3x3_x4_0_110 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_108

theorem s_Grid3x3_x4_0_111 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [8, 10, 11], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_109 s_Grid3x3_x4_0_110

theorem s_Grid3x3_x4_0_112 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [14, 18], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_111

theorem s_Grid3x3_x4_0_113 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_114 : FcLB (evalCNF [[8, 11], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_115 : FcLB (evalCNF [[9, 14], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_116 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_117 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_118 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_119 : FcLB (evalCNF [[14, 18], [16, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_120 : FcLB (evalCNF [[9], [14, 18], [16, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_119

theorem s_Grid3x3_x4_0_121 : FcLB (evalCNF [[9], [11], [14, 18], [16, 18]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_120

theorem s_Grid3x3_x4_0_122 : FcLB (evalCNF [[8, 9], [9, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_123 : FcLB (evalCNF [[18], [8, 9], [9, 14]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_122

theorem s_Grid3x3_x4_0_124 : FcLB (evalCNF [[11], [18], [8, 9], [9, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_123

theorem s_Grid3x3_x4_0_125 : FcLB (evalCNF [[11, 16], [16, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_126 : FcLB (evalCNF [[8], [11, 16], [16, 18]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_125

theorem s_Grid3x3_x4_0_127 : FcLB (evalCNF [[8], [14], [11, 16], [16, 18]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_126

theorem s_Grid3x3_x4_0_128 : FcLB (evalCNF [[8, 9], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_129 : FcLB (evalCNF [[16], [8, 9], [8, 11]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_128

theorem s_Grid3x3_x4_0_130 : FcLB (evalCNF [[14], [16], [8, 9], [8, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_129

theorem s_Grid3x3_x4_0_131 : FcLB (evalCNF [[8, 11], [11, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_132 : FcLB (evalCNF [[9], [8, 11], [11, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_131

theorem s_Grid3x3_x4_0_133 : FcLB (evalCNF [[9], [18], [8, 11], [11, 16]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_132

theorem s_Grid3x3_x4_0_134 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 false = [[9], [11], [14, 18], [16, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [16, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 true = [[9, 14], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 false = [[8], [14], [11, 16], [16, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [11, 16], [16, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 true = [[8, 11], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 false = [[8], [16], [9, 14], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[8], [16], [9, 14], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 true = [[8, 9], [9, 14], [14, 18], [16, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [14, 18], [16, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 false = [[9], [18], [8, 11], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 11], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 true = [[8, 9], [8, 11], [11, 16], [16, 18]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 11], [11, 16], [16, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 false = [[11], [18], [8, 9], [9, 14]] := rfl
  have hn0_16 : isNormCNF [[11], [18], [8, 9], [9, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 true = [[8, 9], [8, 11], [9, 14], [14, 18]] := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 false = [[14], [16], [8, 9], [8, 11]] := rfl
  have hn0_18 : isNormCNF [[14], [16], [8, 9], [8, 11]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 true = [[8, 9], [8, 11], [9, 14], [11, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_127 rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_127 rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_127 rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_127 rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_118) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_133 rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_116)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_135 : FcLB (evalCNF [[8, 9], [9, 14], [11, 16], [14, 18], [16, 18], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_134

theorem s_Grid3x3_x4_0_136 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [16, 18], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_135

theorem s_Grid3x3_x4_0_137 : FcLB (evalCNF [[8, 9], [11, 16], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_138 : FcLB (evalCNF [[10, 12], [11, 16], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_139 : FcLB (evalCNF [[8, 9], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_97

theorem s_Grid3x3_x4_0_140 : FcLB (evalCNF [[10], [8, 9], [11, 16]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_139

theorem s_Grid3x3_x4_0_141 : FcLB (evalCNF [[10, 12], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_100

theorem s_Grid3x3_x4_0_142 : FcLB (evalCNF [[8], [10, 12], [11, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_141

theorem s_Grid3x3_x4_0_143 : FcLB (evalCNF [[11, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_103

theorem s_Grid3x3_x4_0_144 : FcLB (evalCNF [[8], [11, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_143

theorem s_Grid3x3_x4_0_145 : FcLB (evalCNF [[8], [10], [11, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_144

theorem s_Grid3x3_x4_0_146 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_137 s_Grid3x3_x4_0_138 s_Grid3x3_x4_0_140 s_Grid3x3_x4_0_142 s_Grid3x3_x4_0_145

theorem s_Grid3x3_x4_0_147 : FcLB (evalCNF [[14], [8, 9], [10, 12], [11, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_146

theorem s_Grid3x3_x4_0_148 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_146

theorem s_Grid3x3_x4_0_149 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_147 s_Grid3x3_x4_0_148

theorem s_Grid3x3_x4_0_150 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 16], [14, 18], [8, 10, 11], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_136 s_Grid3x3_x4_0_149

theorem s_Grid3x3_x4_0_151 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [14, 18], [8, 10, 11], [11, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_150

theorem s_Grid3x3_x4_0_152 : FcLB (evalCNF [[10, 12], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_153 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_154 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_155 : FcLB (evalCNF [[10, 11], [11, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_156 : FcLB (evalCNF [[11, 16], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_157 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_158 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_159 : FcLB (evalCNF [[17], [10, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_158

theorem s_Grid3x3_x4_0_160 : FcLB (evalCNF [[16], [17], [10, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_159

theorem s_Grid3x3_x4_0_161 : FcLB (evalCNF [[12, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_162 : FcLB (evalCNF [[10], [12, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_161

theorem s_Grid3x3_x4_0_163 : FcLB (evalCNF [[10], [16], [12, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_162

theorem s_Grid3x3_x4_0_164 : FcLB (evalCNF [[10, 11], [11, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_165 : FcLB (evalCNF [[19], [10, 11], [11, 16]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_164

theorem s_Grid3x3_x4_0_166 : FcLB (evalCNF [[12], [19], [10, 11], [11, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_165

theorem s_Grid3x3_x4_0_167 : FcLB (evalCNF [[16, 19], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_168 : FcLB (evalCNF [[11], [16, 19], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_167

theorem s_Grid3x3_x4_0_169 : FcLB (evalCNF [[11], [12], [16, 19], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_168

theorem s_Grid3x3_x4_0_170 : FcLB (evalCNF [[11, 16], [16, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_171 : FcLB (evalCNF [[17], [11, 16], [16, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_170

theorem s_Grid3x3_x4_0_172 : FcLB (evalCNF [[10], [17], [11, 16], [16, 19]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_171

theorem s_Grid3x3_x4_0_173 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 false = [[11], [12], [16, 19], [17, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [16, 19], [17, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 true = [[11, 16], [12, 17], [16, 19], [17, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 11 false = [[10], [16], [12, 17], [17, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [12, 17], [17, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 11 true = [[10, 12], [12, 17], [16, 19], [17, 19]] := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 12 false = [[10], [17], [11, 16], [16, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 16], [16, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 12 true = [[10, 11], [11, 16], [16, 19], [17, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 16], [16, 19], [17, 19]] = true := rfl
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 false = [[11], [19], [10, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[11], [19], [10, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 true = [[10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 16], [16, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_163 rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_169 rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_166 rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_160 rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_163 rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_163 rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_163 rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_163 rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_152)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_166 rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_160 rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_166 rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_160 rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_166 rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_174 : FcLB (evalCNF [[10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_173

theorem s_Grid3x3_x4_0_175 : FcLB (evalCNF [[10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_174

theorem s_Grid3x3_x4_0_176 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_177 : FcLB (evalCNF [[17], [10, 11], [10, 12], [11, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_176

theorem s_Grid3x3_x4_0_178 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_179 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_177 s_Grid3x3_x4_0_178

theorem s_Grid3x3_x4_0_180 : FcLB (evalCNF [[11, 15], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_181 : FcLB (evalCNF [[10, 12], [11, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_182 : FcLB (evalCNF [[15], [17, 19]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_32

theorem s_Grid3x3_x4_0_183 : FcLB (evalCNF [[11, 15], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_182

theorem s_Grid3x3_x4_0_184 : FcLB (evalCNF [[12], [11, 15], [17, 19]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_183

theorem s_Grid3x3_x4_0_185 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Grid3x3_x4_0_186 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_185

theorem s_Grid3x3_x4_0_187 : FcLB (evalCNF [[15], [10, 12]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_186

theorem s_Grid3x3_x4_0_188 : FcLB (evalCNF [[10, 12], [11, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_187

theorem s_Grid3x3_x4_0_189 : FcLB (evalCNF [[17], [10, 12], [11, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_188

theorem s_Grid3x3_x4_0_190 : FcLB (evalCNF [[11, 15]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_62

theorem s_Grid3x3_x4_0_191 : FcLB (evalCNF [[17], [11, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_190

theorem s_Grid3x3_x4_0_192 : FcLB (evalCNF [[12], [17], [11, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_191

theorem s_Grid3x3_x4_0_193 : FcLB (evalCNF [[10, 12], [11, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_180 s_Grid3x3_x4_0_181 s_Grid3x3_x4_0_184 s_Grid3x3_x4_0_189 s_Grid3x3_x4_0_192

theorem s_Grid3x3_x4_0_194 : FcLB (evalCNF [[10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_179 s_Grid3x3_x4_0_193

theorem s_Grid3x3_x4_0_195 : FcLB (evalCNF [[10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_194

theorem s_Grid3x3_x4_0_196 : FcLB (evalCNF [[10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_175 s_Grid3x3_x4_0_195

theorem s_Grid3x3_x4_0_197 : FcLB (evalCNF [[8, 9], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_196

theorem s_Grid3x3_x4_0_198 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_199 : FcLB (evalCNF [[18], [15, 16], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_198

theorem s_Grid3x3_x4_0_200 : FcLB (evalCNF [[15, 16], [15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_201 : FcLB (evalCNF [[14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_199 s_Grid3x3_x4_0_200

theorem s_Grid3x3_x4_0_202 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_203 : FcLB (evalCNF [[15, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_204 : FcLB (evalCNF [[14, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_28

theorem s_Grid3x3_x4_0_205 : FcLB (evalCNF [[19], [14, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_204

theorem s_Grid3x3_x4_0_206 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_33

theorem s_Grid3x3_x4_0_207 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_206

theorem s_Grid3x3_x4_0_208 : FcLB (evalCNF [[18], [15, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_78

theorem s_Grid3x3_x4_0_209 : FcLB (evalCNF [[18], [19], [15, 16]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_208

theorem s_Grid3x3_x4_0_210 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_202 s_Grid3x3_x4_0_203 s_Grid3x3_x4_0_205 s_Grid3x3_x4_0_207 s_Grid3x3_x4_0_209

theorem s_Grid3x3_x4_0_211 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_201 s_Grid3x3_x4_0_210

theorem s_Grid3x3_x4_0_212 : FcLB (evalCNF [[9], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_211

theorem s_Grid3x3_x4_0_213 : FcLB (evalCNF [[9, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_211

theorem s_Grid3x3_x4_0_214 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_212 s_Grid3x3_x4_0_213

theorem s_Grid3x3_x4_0_215 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_214

theorem s_Grid3x3_x4_0_216 : FcLB (evalCNF [[9], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_194

theorem s_Grid3x3_x4_0_217 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_218 : FcLB (evalCNF [[17], [10, 11], [10, 12], [11, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_217

theorem s_Grid3x3_x4_0_219 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_220 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_218 s_Grid3x3_x4_0_219

theorem s_Grid3x3_x4_0_221 : FcLB (evalCNF [[10, 12], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_222 : FcLB (evalCNF [[10, 12], [11, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_223 : FcLB (evalCNF [[10, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_82

theorem s_Grid3x3_x4_0_224 : FcLB (evalCNF [[15], [10, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_223

theorem s_Grid3x3_x4_0_225 : FcLB (evalCNF [[12], [11, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_104

theorem s_Grid3x3_x4_0_226 : FcLB (evalCNF [[10, 12], [11, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_225

theorem s_Grid3x3_x4_0_227 : FcLB (evalCNF [[17], [10, 12], [11, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_226

theorem s_Grid3x3_x4_0_228 : FcLB (evalCNF [[15], [17], [10, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_75

theorem s_Grid3x3_x4_0_229 : FcLB (evalCNF [[10, 12], [11, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_221 s_Grid3x3_x4_0_222 s_Grid3x3_x4_0_224 s_Grid3x3_x4_0_227 s_Grid3x3_x4_0_228

theorem s_Grid3x3_x4_0_230 : FcLB (evalCNF [[10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_220 s_Grid3x3_x4_0_229

theorem s_Grid3x3_x4_0_231 : FcLB (evalCNF [[8, 9], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_230

theorem s_Grid3x3_x4_0_232 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 12 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_216 s_Grid3x3_x4_0_231

theorem s_Grid3x3_x4_0_233 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232

theorem s_Grid3x3_x4_0_234 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_235 : FcLB (evalCNF [[10, 11], [11, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_236 : FcLB (evalCNF [[11, 16], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_237 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_238 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_239 : FcLB (evalCNF [[10, 12], [12, 17], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_240 : FcLB (evalCNF [[16, 19], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_241 : FcLB (evalCNF [[12], [16, 19], [17, 19]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_240

theorem s_Grid3x3_x4_0_242 : FcLB (evalCNF [[11], [12], [16, 19], [17, 19]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_241

theorem s_Grid3x3_x4_0_243 : FcLB (evalCNF [[10, 12], [12, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_244 : FcLB (evalCNF [[19], [10, 12], [12, 17]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_243

theorem s_Grid3x3_x4_0_245 : FcLB (evalCNF [[11], [19], [10, 12], [12, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_244

theorem s_Grid3x3_x4_0_246 : FcLB (evalCNF [[11, 16], [16, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_247 : FcLB (evalCNF [[10], [11, 16], [16, 19]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_246

theorem s_Grid3x3_x4_0_248 : FcLB (evalCNF [[10], [17], [11, 16], [16, 19]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_247

theorem s_Grid3x3_x4_0_249 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

end FcKernel.Certs
