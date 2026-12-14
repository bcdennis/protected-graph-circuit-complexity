import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_W5_rim_p_0 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_W5_rim_p_1 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_0

theorem s_W5_rim_p_2 : FcLB (evalCNF [[6], [11, 12]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_1

theorem s_W5_rim_p_3 : FcLB (evalCNF [[6, 14], [11, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_2

theorem s_W5_rim_p_4 : FcLB (evalCNF [[11, 12], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_5 : FcLB (evalCNF [[11, 12], [6, 11, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_4

theorem s_W5_rim_p_6 : FcLB (evalCNF [[11, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_7 : FcLB (evalCNF [[11, 12], [12, 13, 14]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_6

theorem s_W5_rim_p_8 : FcLB (evalCNF [[6, 11], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_9 : FcLB (evalCNF [[6, 14], [6, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_8

theorem s_W5_rim_p_10 : FcLB (evalCNF [[11, 12], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_11 : FcLB (evalCNF [[14], [11, 12], [11, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_10

theorem s_W5_rim_p_12 : FcLB (evalCNF [[6], [11, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_6

theorem s_W5_rim_p_13 : FcLB (evalCNF [[6, 14], [13, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_14 : FcLB (evalCNF [[11], [6, 14], [13, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_13

theorem s_W5_rim_p_15 : FcLB (evalCNF [[6, 11], [6, 14], [11, 12], [12, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_16 : FcLB (evalCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]]) 6 :=
  have hn : isNormCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 false = [[14], [11, 12], [11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [11, 12], [11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 true = [[11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[11, 12], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 false = [[12], [6, 13], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [6, 13], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 true = [[6, 14], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 false = [[11], [6, 14], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[11], [6, 14], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 true = [[6, 14], [6, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 14], [6, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 false = [[6, 11], [6, 14], [11, 12], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 11], [6, 14], [11, 12], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 true = [[6, 14], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 false = [[6], [11, 12], [12, 13]] := rfl
  have hr1_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 true = [[11, 12], [6, 11, 13]] := rfl
  cnf_first_gate (vs := [6, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_11) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_9) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_9)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_15) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_3) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_15) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_3)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_14) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_9) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_9)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_12) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_17 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_W5_rim_p_18 : FcLB (evalCNF [[6, 13]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_19 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_W5_rim_p_20 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_19

theorem s_W5_rim_p_21 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_W5_rim_p_22 : FcLB (evalCNF [[6], [13]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_21

theorem s_W5_rim_p_23 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_W5_rim_p_24 : FcLB (evalCNF [[6], [14]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_23

theorem s_W5_rim_p_25 : FcLB (evalCNF [[6, 13], [6, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[6, 13], [6, 14], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 false = [[13], [14]] := rfl
  have hn0_6 : isNormCNF [[13], [14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 true = [[13, 14]] := rfl
  have hn1_6 : isNormCNF [[13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 false = [[6], [14]] := rfl
  have hn0_13 : isNormCNF [[6], [14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 true = [[6, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 false = [[6], [13]] := rfl
  have hr1_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 true = [[6, 13]] := rfl
  cnf_first_gate (vs := [6, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_24) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_20) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_24) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_20)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_22) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_18) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_22) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_22) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_18) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_22) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_18)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_26 : FcLB (evalCNF [[6, 14], [13, 14], [6, 11, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_25

theorem s_W5_rim_p_27 : FcLB (evalCNF [[6, 14], [6, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_26

theorem s_W5_rim_p_28 : FcLB (evalCNF [[6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_16 s_W5_rim_p_27

theorem s_W5_rim_p_29 : FcLB (evalCNF [[6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_28

theorem s_W5_rim_p_30 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_31 : FcLB (evalCNF [[7, 8], [7, 11], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_32 : FcLB (evalCNF [[7, 8], [8, 10], [6, 7, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_31

theorem s_W5_rim_p_33 : FcLB (evalCNF [[7, 8], [8, 10], [6, 7, 11], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_30 s_W5_rim_p_32

theorem s_W5_rim_p_34 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11, 12], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_33

theorem s_W5_rim_p_35 : FcLB (evalCNF [[6, 7], [6, 14], [7, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_36 : FcLB (evalCNF [[6, 14], [8, 10], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_37 : FcLB (evalCNF [[7, 8], [8, 10], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_38 : FcLB (evalCNF [[6, 7], [6, 14], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_39 : FcLB (evalCNF [[6, 7], [6, 14], [7, 8], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_40 : FcLB (evalCNF [[6, 7], [7, 8], [8, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_41 : FcLB (evalCNF [[8, 10], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_42 : FcLB (evalCNF [[7], [8, 10], [10, 12]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_41

theorem s_W5_rim_p_43 : FcLB (evalCNF [[7], [14], [8, 10], [10, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_42

theorem s_W5_rim_p_44 : FcLB (evalCNF [[6, 7], [7, 8]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_45 : FcLB (evalCNF [[10], [6, 7], [7, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_44

theorem s_W5_rim_p_46 : FcLB (evalCNF [[10], [14], [6, 7], [7, 8]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_45

theorem s_W5_rim_p_47 : FcLB (evalCNF [[10, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_48 : FcLB (evalCNF [[6], [10, 12], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_47

theorem s_W5_rim_p_49 : FcLB (evalCNF [[6], [8], [10, 12], [12, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_48

theorem s_W5_rim_p_50 : FcLB (evalCNF [[6, 7], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_51 : FcLB (evalCNF [[12], [6, 7], [6, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_50

theorem s_W5_rim_p_52 : FcLB (evalCNF [[8], [12], [6, 7], [6, 14]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_51

theorem s_W5_rim_p_53 : FcLB (evalCNF [[6, 14], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_54 : FcLB (evalCNF [[7], [6, 14], [12, 14]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_53

theorem s_W5_rim_p_55 : FcLB (evalCNF [[7], [10], [6, 14], [12, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_54

theorem s_W5_rim_p_56 : FcLB (evalCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]]) 8 :=
  have hn : isNormCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 6 false = [[7], [14], [8, 10], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[7], [14], [8, 10], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 6 true = [[7, 8], [8, 10], [10, 12], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 7 false = [[6], [8], [10, 12], [12, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [10, 12], [12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 7 true = [[6, 14], [8, 10], [10, 12], [12, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 14], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 8 false = [[7], [10], [6, 14], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [6, 14], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 8 true = [[6, 7], [6, 14], [10, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 7], [6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 10 false = [[8], [12], [6, 7], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [6, 7], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 10 true = [[6, 7], [6, 14], [7, 8], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 14], [7, 8], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 7], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 7], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 12 true = [[6, 7], [6, 14], [7, 8], [8, 10]] := rfl
  have hr0_14 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [7, 8], [8, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [7, 8], [8, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 14 true = [[6, 7], [7, 8], [8, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_7 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_49 rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_36)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_43 rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_37)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_43 rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_39) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_37)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_43 rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_40) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_37) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_37)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_49 rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_36)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_49 rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_39) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_36)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_49 rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_40) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_36)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_55 rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_39) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_38)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_55 rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_40) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_38) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_38)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_39) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_52 rfl (le_of_ble rfl) s_W5_rim_p_39) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_40) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_39) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_39)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_40) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_57 : FcLB (evalCNF [[6, 14], [7, 8], [8, 10], [10, 12], [6, 7, 13], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_56

theorem s_W5_rim_p_58 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_59 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W5_rim_p_60 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_59

theorem s_W5_rim_p_61 : FcLB (evalCNF [[13], [14]]) 1 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_21

theorem s_W5_rim_p_62 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_W5_rim_p_63 : FcLB (evalCNF [[6], [14]]) 1 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_62

theorem s_W5_rim_p_64 : FcLB (evalCNF [[6, 13], [6, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[6, 13], [6, 14], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 false = [[13], [14]] := rfl
  have hr1_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 true = [[13, 14]] := rfl
  have hr0_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 false = [[6], [14]] := rfl
  have hn0_13 : isNormCNF [[6], [14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 true = [[6, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 false = [[6], [13]] := rfl
  have hn0_14 : isNormCNF [[6], [13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 true = [[6, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 13]] = true := rfl
  cnf_first_gate (vs := [6, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_61) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_61) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_58) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_58)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_61) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_61) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_58) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_58)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_63) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_63) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_60) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_60)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_65 : FcLB (evalCNF [[6, 13], [6, 14], [12, 13, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_64

theorem s_W5_rim_p_66 : FcLB (evalCNF [[6, 14], [6, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_65

theorem s_W5_rim_p_67 : FcLB (evalCNF [[6, 14], [12, 13, 14], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_66

theorem s_W5_rim_p_68 : FcLB (evalCNF [[6, 14], [7, 8], [12, 13, 14], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_67

theorem s_W5_rim_p_69 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_70 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_69

theorem s_W5_rim_p_71 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_26

theorem s_W5_rim_p_72 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_71

theorem s_W5_rim_p_73 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_74 : FcLB (evalCNF [[13], [7, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_73

theorem s_W5_rim_p_75 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_74

theorem s_W5_rim_p_76 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_25

theorem s_W5_rim_p_77 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_76

theorem s_W5_rim_p_78 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_77

theorem s_W5_rim_p_79 : FcLB (evalCNF [[6], [7, 8], [8, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_73

theorem s_W5_rim_p_80 : FcLB (evalCNF [[6, 14], [7, 8], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_79

theorem s_W5_rim_p_81 : FcLB (evalCNF [[6, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_59

theorem s_W5_rim_p_82 : FcLB (evalCNF [[13, 14]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_19

theorem s_W5_rim_p_83 : FcLB (evalCNF [[6], [13]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_62

theorem s_W5_rim_p_84 : FcLB (evalCNF [[13], [14]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_23

theorem s_W5_rim_p_85 : FcLB (evalCNF [[6, 13], [6, 14], [13, 14]]) 4 :=
  have hn : isNormCNF [[6, 13], [6, 14], [13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 false = [[13], [14]] := rfl
  have hn0_6 : isNormCNF [[13], [14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [6, 14], [13, 14]] 6 true = [[13, 14]] := rfl
  have hn1_6 : isNormCNF [[13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 false = [[6], [14]] := rfl
  have hn0_13 : isNormCNF [[6], [14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [6, 14], [13, 14]] 13 true = [[6, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 false = [[6], [13]] := rfl
  have hr1_14 : restrictCNF [[6, 13], [6, 14], [13, 14]] 14 true = [[6, 13]] := rfl
  cnf_first_gate (vs := [6, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_84) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_84) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_82) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_82)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_83) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_81) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_83) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_81)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_83) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_81) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_83) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_81)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_86 : FcLB (evalCNF [[6, 14], [13, 14], [6, 11, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_85

theorem s_W5_rim_p_87 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_86

theorem s_W5_rim_p_88 : FcLB (evalCNF [[8], [6, 14], [10, 11], [13, 14], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_87

theorem s_W5_rim_p_89 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_85

theorem s_W5_rim_p_90 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_89

theorem s_W5_rim_p_91 : FcLB (evalCNF [[10], [6, 14], [7, 8], [13, 14], [6, 7, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_90

theorem s_W5_rim_p_92 : FcLB (evalCNF [[6], [13], [7, 8], [8, 10], [10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_79

theorem s_W5_rim_p_93 : FcLB (evalCNF [[7, 8], [8, 10], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_94 : FcLB (evalCNF [[14], [7, 8], [8, 10], [10, 11], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_93

theorem s_W5_rim_p_95 : FcLB (evalCNF [[14], [7, 8], [8, 10], [10, 11], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_30

theorem s_W5_rim_p_96 : FcLB (evalCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]]) 9 :=
  have hn : isNormCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 6 false = [[14], [7, 8], [8, 10], [10, 11], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [7, 8], [8, 10], [10, 11], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 6 true = [[7, 8], [8, 10], [10, 11], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [8, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 7 false = [[8], [6, 14], [10, 11], [13, 14], [6, 11, 13]] := rfl
  have hr1_7 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 7 true = [[6, 14], [8, 10], [10, 11], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 14], [8, 10], [10, 11], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 8 false = [[7], [10], [6, 14], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [6, 14], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 8 true = [[6, 14], [10, 11], [13, 14], [6, 7, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 11], [13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 10 false = [[8], [11], [6, 14], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [11], [6, 14], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 10 true = [[6, 14], [7, 8], [13, 14], [6, 7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [7, 8], [13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 11 false = [[10], [6, 14], [7, 8], [13, 14], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 14], [7, 8], [13, 14], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 11 true = [[6, 14], [7, 8], [8, 10], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [7, 8], [8, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 13 false = [[14], [7, 8], [8, 10], [10, 11], [6, 7, 11]] := rfl
  have hn0_13 : isNormCNF [[14], [7, 8], [8, 10], [10, 11], [6, 7, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 13 true = [[6, 14], [7, 8], [8, 10], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [7, 8], [8, 10], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 14 false = [[6], [13], [7, 8], [8, 10], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [7, 8], [8, 10], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] 14 true = [[7, 8], [8, 10], [10, 11], [6, 7, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [8, 10], [10, 11], [6, 7, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_75) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_75) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_94) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_75) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_75)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_78)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_7 rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km4 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_95) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_88) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_78) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_72)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_78) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_78)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_95) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_80) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_78) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_78)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km3 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_72)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_95) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_80) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_72)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_72) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_72)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_95) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_91) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_92) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_70)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_97 : FcLB (evalCNF [[8], [6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_28

theorem s_W5_rim_p_98 : FcLB (evalCNF [[7, 8], [8, 10], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_99 : FcLB (evalCNF [[6, 7], [6, 14], [7, 8], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_100 : FcLB (evalCNF [[6, 7], [6, 14], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_101 : FcLB (evalCNF [[6, 7], [7, 8], [8, 10], [10, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_102 : FcLB (evalCNF [[6, 14], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_103 : FcLB (evalCNF [[10], [6, 14], [12, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_102

theorem s_W5_rim_p_104 : FcLB (evalCNF [[7], [10], [6, 14], [12, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_103

theorem s_W5_rim_p_105 : FcLB (evalCNF [[8, 10], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_106 : FcLB (evalCNF [[14], [8, 10], [10, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_105

theorem s_W5_rim_p_107 : FcLB (evalCNF [[7], [14], [8, 10], [10, 12]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_106

theorem s_W5_rim_p_108 : FcLB (evalCNF [[6, 7], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_109 : FcLB (evalCNF [[8], [6, 7], [6, 14]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_108

theorem s_W5_rim_p_110 : FcLB (evalCNF [[8], [12], [6, 7], [6, 14]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_109

theorem s_W5_rim_p_111 : FcLB (evalCNF [[7, 8], [8, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_112 : FcLB (evalCNF [[6], [7, 8], [8, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_111

theorem s_W5_rim_p_113 : FcLB (evalCNF [[6], [12], [7, 8], [8, 10]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_112

theorem s_W5_rim_p_114 : FcLB (evalCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]]) 8 :=
  have hn : isNormCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 6 false = [[7], [14], [8, 10], [10, 12]] := rfl
  have hn0_6 : isNormCNF [[7], [14], [8, 10], [10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 6 true = [[7, 8], [8, 10], [10, 12], [12, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 7 false = [[6], [8], [10, 12], [12, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [8], [10, 12], [12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 7 true = [[6, 14], [8, 10], [10, 12], [12, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 14], [8, 10], [10, 12], [12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 8 false = [[7], [10], [6, 14], [12, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [6, 14], [12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 8 true = [[6, 7], [6, 14], [10, 12], [12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 7], [6, 14], [10, 12], [12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 10 false = [[8], [12], [6, 7], [6, 14]] := rfl
  have hn0_10 : isNormCNF [[8], [12], [6, 7], [6, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 10 true = [[6, 7], [6, 14], [7, 8], [12, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 14], [7, 8], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 12 false = [[10], [14], [6, 7], [7, 8]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [6, 7], [7, 8]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 12 true = [[6, 7], [6, 14], [7, 8], [8, 10]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [6, 14], [7, 8], [8, 10]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 14 false = [[6], [12], [7, 8], [8, 10]] := rfl
  have hn0_14 : isNormCNF [[6], [12], [7, 8], [8, 10]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [6, 14], [7, 8], [8, 10], [10, 12], [12, 14]] 14 true = [[6, 7], [7, 8], [8, 10], [10, 12]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [7, 8], [8, 10], [10, 12]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_107 rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_107 rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_107 rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_107 rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_98)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_107 rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_101) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_98) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_98)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_104 rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_110 rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn1_7 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_7 hr0_7 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_113 rfl (le_of_ble rfl) s_W5_rim_p_101) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_101) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_36) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_101)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_110 rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_104 rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_104 rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_101) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_100) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_100)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_110 rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_99)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_110 rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_101) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_99) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_99)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_46 rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_101) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_35) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_35)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_115 : FcLB (evalCNF [[6, 14], [7, 8], [8, 10], [12, 14], [6, 7, 11], [10, 11, 12]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_114

theorem s_W5_rim_p_116 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_W5_rim_p_117 : FcLB (evalCNF [[11, 12]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_116

theorem s_W5_rim_p_118 : FcLB (evalCNF [[14], [11, 12]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_117

theorem s_W5_rim_p_119 : FcLB (evalCNF [[6, 14], [11, 12]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_118

theorem s_W5_rim_p_120 : FcLB (evalCNF [[6, 14], [12, 13, 14]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_102

theorem s_W5_rim_p_121 : FcLB (evalCNF [[11, 12], [12, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_122 : FcLB (evalCNF [[6], [11, 12], [12, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_121

theorem s_W5_rim_p_123 : FcLB (evalCNF [[14], [11, 12], [11, 13]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_4

theorem s_W5_rim_p_124 : FcLB (evalCNF [[6, 13], [6, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_125 : FcLB (evalCNF [[12], [6, 13], [6, 14]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_124

theorem s_W5_rim_p_126 : FcLB (evalCNF [[6, 11], [6, 14], [11, 12], [12, 14]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_W5_rim_p_127 : FcLB (evalCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]]) 6 :=
  have hn : isNormCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 false = [[14], [11, 12], [11, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 6 true = [[11, 12], [12, 13, 14]] := rfl
  have hr0_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 false = [[12], [6, 13], [6, 14]] := rfl
  have hn0_11 : isNormCNF [[12], [6, 13], [6, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 11 true = [[6, 14], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 false = [[11], [6, 14], [13, 14]] := rfl
  have hn0_12 : isNormCNF [[11], [6, 14], [13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 12 true = [[6, 14], [6, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 14], [6, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 false = [[6, 11], [6, 14], [11, 12], [12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 11], [6, 14], [11, 12], [12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 13 true = [[6, 14], [11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 false = [[6], [11, 12], [12, 13]] := rfl
  have hn0_14 : isNormCNF [[6], [11, 12], [12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [11, 12], [6, 11, 13], [12, 13, 14]] 14 true = [[11, 12], [6, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [6, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_123) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_7) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_7)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_120) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_125) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_120) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_120)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_126) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_119) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_126) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_119)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_122) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_5)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_W5_rim_p_128 : FcLB (evalCNF [[6, 14], [11, 12], [12, 13, 14], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_127

theorem s_W5_rim_p_129 : FcLB (evalCNF [[8], [6, 14], [11, 12], [12, 13, 14], [6, 7, 11, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_128

theorem s_W5_rim_p_130 : FcLB (evalCNF [[7, 8], [8, 10], [7, 11, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_31

theorem s_W5_rim_p_131 : FcLB (evalCNF [[7, 8], [8, 10], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_93 s_W5_rim_p_130

theorem s_W5_rim_p_132 : FcLB (evalCNF [[14], [7, 8], [8, 10], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_131

theorem s_W5_rim_p_133 : FcLB (evalCNF [[7, 8], [8, 10], [12, 13], [10, 11, 12]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_134 : FcLB (evalCNF [[6], [7, 8], [8, 10], [12, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_133

theorem s_W5_rim_p_135 : FcLB (evalCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 11 :=
  have hn : isNormCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 6 false = [[14], [7, 8], [8, 10], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_6 : isNormCNF [[14], [7, 8], [8, 10], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 6 true = [[7, 8], [8, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [8, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 7 false = [[8], [6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [6, 14], [6, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 7 true = [[6, 14], [8, 10], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 14], [8, 10], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 8 false = [[7], [10], [6, 14], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [10], [6, 14], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 8 true = [[6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 10 false = [[8], [6, 14], [11, 12], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[8], [6, 14], [11, 12], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 10 true = [[6, 14], [7, 8], [12, 13, 14], [6, 7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [7, 8], [12, 13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 11 false = [[6, 14], [7, 8], [8, 10], [10, 12], [6, 7, 13], [12, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[6, 14], [7, 8], [8, 10], [10, 12], [6, 7, 13], [12, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 11 true = [[6, 14], [7, 8], [8, 10], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [7, 8], [8, 10], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 12 false = [[6, 14], [7, 8], [8, 10], [10, 11], [13, 14], [6, 7, 11, 13]] := rfl
  have hr1_12 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 12 true = [[6, 14], [7, 8], [8, 10], [6, 7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 14], [7, 8], [8, 10], [6, 7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 13 false = [[6, 14], [7, 8], [8, 10], [12, 14], [6, 7, 11], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 14], [7, 8], [8, 10], [12, 14], [6, 7, 11], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 13 true = [[6, 14], [7, 8], [8, 10], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 14 false = [[6], [7, 8], [8, 10], [12, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[6], [7, 8], [8, 10], [12, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [7, 8], [8, 10], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]] 14 true = [[7, 8], [8, 10], [10, 11, 12], [6, 7, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [8, 10], [10, 11, 12], [6, 7, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km4 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_68) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_115)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_132) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34) (fg_km6 hn hn1_6 hr1_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_134 rfl (le_of_ble rfl) s_W5_rim_p_34) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_68) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km2_d2 hn hn0_7 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34) (fg_km3 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_97) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_68) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km3 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_29)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_29) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_68) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_129) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_68) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_68)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km4 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_57)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_57) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_96) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_115) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_34)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_136 : FcLB (evalCNF [[7, 8], [8, 10], [1, 6, 14], [10, 11, 12], [12, 13, 14], [6, 7, 11, 13]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_135

theorem s_W5_rim_p_137 : FcLB (evalCNF [[7, 13], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_138 : FcLB (evalCNF [[1, 14], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_139 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_140 : FcLB (evalCNF [[12], [7, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_139

theorem s_W5_rim_p_141 : FcLB (evalCNF [[7, 13], [10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_140

theorem s_W5_rim_p_142 : FcLB (evalCNF [[14], [7, 13], [10, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_141

theorem s_W5_rim_p_143 : FcLB (evalCNF [[1]]) 0 :=
  cnf_triv [[1]]

theorem s_W5_rim_p_144 : FcLB (evalCNF [[1, 14]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_143

theorem s_W5_rim_p_145 : FcLB (evalCNF [[12], [1, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_144

theorem s_W5_rim_p_146 : FcLB (evalCNF [[1, 14], [10, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_145

theorem s_W5_rim_p_147 : FcLB (evalCNF [[13], [1, 14], [10, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_146

theorem s_W5_rim_p_148 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_116

theorem s_W5_rim_p_149 : FcLB (evalCNF [[13], [10, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_148

theorem s_W5_rim_p_150 : FcLB (evalCNF [[13], [14], [10, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_149

theorem s_W5_rim_p_151 : FcLB (evalCNF [[1, 14], [7, 13], [10, 12], [12, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 7) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_137 s_W5_rim_p_138 s_W5_rim_p_142 s_W5_rim_p_147 s_W5_rim_p_150

theorem s_W5_rim_p_152 : FcLB (evalCNF [[1, 14], [7, 8], [7, 13], [10, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_151

theorem s_W5_rim_p_153 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_0

theorem s_W5_rim_p_154 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_116

theorem s_W5_rim_p_155 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_W5_rim_p_156 : FcLB (evalCNF [[11], [13]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_155

theorem s_W5_rim_p_157 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_W5_rim_p_158 : FcLB (evalCNF [[12], [13]]) 1 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_157

theorem s_W5_rim_p_159 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_156) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_153) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_156) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_158) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_158) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_154) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_154)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_156) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_156) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_153) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_160 : FcLB (evalCNF [[11, 12], [12, 13], [7, 11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_159

theorem s_W5_rim_p_161 : FcLB (evalCNF [[12, 13], [7, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_160

theorem s_W5_rim_p_162 : FcLB (evalCNF [[7, 8], [12, 13], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_161

theorem s_W5_rim_p_163 : FcLB (evalCNF [[1], [7, 8], [12, 13], [7, 11, 13], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_162

theorem s_W5_rim_p_164 : FcLB (evalCNF [[10, 11], [13, 14], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_165 : FcLB (evalCNF [[7, 8], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_166 : FcLB (evalCNF [[11], [13, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_58

theorem s_W5_rim_p_167 : FcLB (evalCNF [[10, 11], [13, 14]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_166

theorem s_W5_rim_p_168 : FcLB (evalCNF [[7], [10, 11], [13, 14]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_167

theorem s_W5_rim_p_169 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_W5_rim_p_170 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_169

theorem s_W5_rim_p_171 : FcLB (evalCNF [[11], [7, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_170

theorem s_W5_rim_p_172 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_171

theorem s_W5_rim_p_173 : FcLB (evalCNF [[13], [7, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_172

theorem s_W5_rim_p_174 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_0

theorem s_W5_rim_p_175 : FcLB (evalCNF [[13], [10, 11]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_174

theorem s_W5_rim_p_176 : FcLB (evalCNF [[7], [13], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_175

theorem s_W5_rim_p_177 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [7, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_W5_rim_p_164 s_W5_rim_p_165 s_W5_rim_p_168 s_W5_rim_p_173 s_W5_rim_p_176

theorem s_W5_rim_p_178 : FcLB (evalCNF [[1, 14], [7, 8], [10, 11], [13, 14], [7, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_177

theorem s_W5_rim_p_179 : FcLB (evalCNF [[1, 14], [11, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_180 : FcLB (evalCNF [[7], [1, 14], [11, 12], [12, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_179

theorem s_W5_rim_p_181 : FcLB (evalCNF [[1, 14], [7, 11], [11, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_182 : FcLB (evalCNF [[1, 14], [7, 8], [7, 11], [11, 12], [12, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_W5_rim_p_180 s_W5_rim_p_181

theorem s_W5_rim_p_183 : FcLB (evalCNF [[1, 14], [7, 8], [7, 11], [12, 14], [10, 11, 12]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_182

theorem s_W5_rim_p_184 : FcLB (evalCNF [[11, 13]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_185 : FcLB (evalCNF [[11], [12]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_157

theorem s_W5_rim_p_186 : FcLB (evalCNF [[11], [13]]) 1 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_21

theorem s_W5_rim_p_187 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_186) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_184) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_186) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_185) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_117) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_185) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_185) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_117) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_185) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_117)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_188 : FcLB (evalCNF [[11, 13], [12, 13], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_187

theorem s_W5_rim_p_189 : FcLB (evalCNF [[11, 13], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_188

theorem s_W5_rim_p_190 : FcLB (evalCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_189

theorem s_W5_rim_p_191 : FcLB (evalCNF [[7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_190

theorem s_W5_rim_p_192 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_17

theorem s_W5_rim_p_193 : FcLB (evalCNF [[11], [12]]) 1 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_155

theorem s_W5_rim_p_194 : FcLB (evalCNF [[12], [13]]) 1 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_21

theorem s_W5_rim_p_195 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_194) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_194) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_192) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_192)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_193) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_193) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_193) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_193) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_1)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_196 : FcLB (evalCNF [[11, 13], [12, 13], [10, 11, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_195

theorem s_W5_rim_p_197 : FcLB (evalCNF [[12, 13], [7, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_196

theorem s_W5_rim_p_198 : FcLB (evalCNF [[7, 11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_197

theorem s_W5_rim_p_199 : FcLB (evalCNF [[1, 14], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_198

theorem s_W5_rim_p_200 : FcLB (evalCNF [[1, 14], [7, 8], [7, 11, 13], [12, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_201 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hn0_12 : isNormCNF [[11], [13]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hn1_12 : isNormCNF [[11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_158) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_158) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_154) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_154)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_158) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_158) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_154) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_154)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_156) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_156) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_153) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_153)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_202 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_201

theorem s_W5_rim_p_203 : FcLB (evalCNF [[11, 13], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_202

theorem s_W5_rim_p_204 : FcLB (evalCNF [[1, 14], [11, 13], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_203

theorem s_W5_rim_p_205 : FcLB (evalCNF [[8], [1, 14], [11, 13], [10, 11, 12], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_204

theorem s_W5_rim_p_206 : FcLB (evalCNF [[11, 12], [11, 13], [12, 13]]) 4 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 false = [[12], [13]] := rfl
  have hn0_11 : isNormCNF [[12], [13]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 13]] 11 true = [[12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 false = [[11], [13]] := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 13]] 12 true = [[11, 13]] := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 false = [[11], [12]] := rfl
  have hn0_13 : isNormCNF [[11], [12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 13]] 13 true = [[11, 12]] := rfl
  have hn1_13 : isNormCNF [[11, 12]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_186) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_184) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_186) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_184)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_185) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_117) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_185) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_186) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_186) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_184) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_184)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_W5_rim_p_207 : FcLB (evalCNF [[11, 12], [12, 13], [7, 11, 13]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_206

theorem s_W5_rim_p_208 : FcLB (evalCNF [[11, 12], [7, 11, 13], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_207

theorem s_W5_rim_p_209 : FcLB (evalCNF [[7, 8], [11, 12], [7, 11, 13], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_208

theorem s_W5_rim_p_210 : FcLB (evalCNF [[1, 14], [7, 8], [11, 12], [7, 11, 13], [12, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_209

theorem s_W5_rim_p_211 : FcLB (evalCNF [[1, 14], [11, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_212 : FcLB (evalCNF [[1, 14], [10, 11, 12], [12, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_211

theorem s_W5_rim_p_213 : FcLB (evalCNF [[7], [1, 14], [10, 11, 12], [12, 13, 14]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_212

theorem s_W5_rim_p_214 : FcLB (evalCNF [[7, 8], [11, 12], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_215 : FcLB (evalCNF [[7, 8], [7, 11, 13], [10, 11, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_214

theorem s_W5_rim_p_216 : FcLB (evalCNF [[14], [7, 8], [7, 11, 13], [10, 11, 12]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_215

theorem s_W5_rim_p_217 : FcLB (evalCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]]) 10 :=
  have hn : isNormCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 1 false = [[14], [7, 8], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_1 : isNormCNF [[14], [7, 8], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_1 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 1 true = [[7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 false = [[8], [1, 14], [11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[8], [1, 14], [11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 7 true = [[1, 14], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[1, 14], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 8 false = [[7], [1, 14], [10, 11, 12], [12, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [1, 14], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 8 true = [[1, 14], [7, 11, 13], [10, 11, 12], [12, 13, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 14], [7, 11, 13], [10, 11, 12], [12, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 false = [[1, 14], [7, 8], [11, 12], [7, 11, 13], [12, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 14], [7, 8], [11, 12], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 10 true = [[1, 14], [7, 8], [7, 11, 13], [12, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[1, 14], [7, 8], [7, 11, 13], [12, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 false = [[1, 14], [7, 8], [7, 13], [10, 12], [12, 13, 14]] := rfl
  have hr1_11 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 11 true = [[1, 14], [7, 8], [12, 13, 14]] := rfl
  have hn1_11 : isNormCNF [[1, 14], [7, 8], [12, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 false = [[1, 14], [7, 8], [10, 11], [13, 14], [7, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[1, 14], [7, 8], [10, 11], [13, 14], [7, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 12 true = [[1, 14], [7, 8], [7, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 14], [7, 8], [7, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 false = [[1, 14], [7, 8], [7, 11], [12, 14], [10, 11, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 14], [7, 8], [7, 11], [12, 14], [10, 11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 13 true = [[1, 14], [7, 8], [10, 11, 12]] := rfl
  have hn1_13 : isNormCNF [[1, 14], [7, 8], [10, 11, 12]] = true := rfl
  have hr0_14 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 false = [[1], [7, 8], [12, 13], [7, 11, 13], [10, 11, 12]] := rfl
  have hn0_14 : isNormCNF [[1], [7, 8], [12, 13], [7, 11, 13], [10, 11, 12]] = true := rfl
  have hr1_14 : restrictCNF [[1, 14], [7, 8], [7, 11, 13], [10, 11, 12], [12, 13, 14]] 14 true = [[7, 8], [7, 11, 13], [10, 11, 12]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [7, 11, 13], [10, 11, 12]] = true := rfl
  cnf_first_gate (vs := [1, 7, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_191) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_191) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_191) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_191) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_191) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_216) (fg_km4 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_191) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_W5_rim_p_191)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_199) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_210) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_205) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_199) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_199)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_213) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_199) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_199)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_W5_rim_p_210) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km4 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_152)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km1_d1 hn hr0_10 rfl (le_of_ble rfl) s_W5_rim_p_210) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_210) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_200)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_210) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_200)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_W5_rim_p_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_152) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_152)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_183)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_178) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_178)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_183) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_163) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_183)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_218 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_26

theorem s_W5_rim_p_219 : FcLB (evalCNF [[8], [6, 14], [10, 11], [13, 14], [6, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_218

theorem s_W5_rim_p_220 : FcLB (evalCNF [[7, 8], [10, 11], [7, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_221 : FcLB (evalCNF [[7, 8], [10, 11], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_220

theorem s_W5_rim_p_222 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_76

theorem s_W5_rim_p_223 : FcLB (evalCNF [[10], [6, 14], [7, 8], [13, 14], [6, 7, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_222

theorem s_W5_rim_p_224 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_W5_rim_p_225 : FcLB (evalCNF [[10, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_224

theorem s_W5_rim_p_226 : FcLB (evalCNF [[8], [10, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_225

theorem s_W5_rim_p_227 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_226

theorem s_W5_rim_p_228 : FcLB (evalCNF [[14], [7, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_227

theorem s_W5_rim_p_229 : FcLB (evalCNF [[6, 14], [7, 8], [10, 11]]) 5 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_228

theorem s_W5_rim_p_230 : FcLB (evalCNF [[7, 8], [10, 11], [6, 7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_231 : FcLB (evalCNF [[14], [7, 8], [10, 11], [6, 7, 11]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_230

theorem s_W5_rim_p_232 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_86

theorem s_W5_rim_p_233 : FcLB (evalCNF [[6, 14], [7, 8], [13, 14], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_232

theorem s_W5_rim_p_234 : FcLB (evalCNF [[6, 14], [13, 14], [6, 7, 11, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_89

theorem s_W5_rim_p_235 : FcLB (evalCNF [[6, 14], [10, 11], [13, 14], [6, 7, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_234

theorem s_W5_rim_p_236 : FcLB (evalCNF [[7], [10, 11]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_174

theorem s_W5_rim_p_237 : FcLB (evalCNF [[7, 8], [10, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_236

theorem s_W5_rim_p_238 : FcLB (evalCNF [[6], [7, 8], [10, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_237

theorem s_W5_rim_p_239 : FcLB (evalCNF [[6], [13], [7, 8], [10, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_238

theorem s_W5_rim_p_240 : FcLB (evalCNF [[14], [7, 8], [10, 11], [7, 11, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_220

theorem s_W5_rim_p_241 : FcLB (evalCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]]) 9 :=
  have hn : isNormCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 6 false = [[14], [7, 8], [10, 11], [7, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[14], [7, 8], [10, 11], [7, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 6 true = [[7, 8], [10, 11], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[7, 8], [10, 11], [13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 7 false = [[8], [6, 14], [10, 11], [13, 14], [6, 11, 13]] := rfl
  have hn0_7 : isNormCNF [[8], [6, 14], [10, 11], [13, 14], [6, 11, 13]] = true := rfl
  have hr1_7 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 7 true = [[6, 14], [10, 11], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 14], [10, 11], [13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 8 false = [[7], [6, 14], [10, 11], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[7], [6, 14], [10, 11], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 8 true = [[6, 14], [10, 11], [13, 14], [6, 7, 11, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 14], [10, 11], [13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_10 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 10 false = [[11], [6, 14], [7, 8], [13, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [6, 14], [7, 8], [13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 10 true = [[6, 14], [7, 8], [13, 14], [6, 7, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[6, 14], [7, 8], [13, 14], [6, 7, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 11 false = [[10], [6, 14], [7, 8], [13, 14], [6, 7, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 14], [7, 8], [13, 14], [6, 7, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 11 true = [[6, 14], [7, 8], [13, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 14], [7, 8], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 13 false = [[14], [7, 8], [10, 11], [6, 7, 11]] := rfl
  have hr1_13 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 13 true = [[6, 14], [7, 8], [10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 14], [7, 8], [10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 14 false = [[6], [13], [7, 8], [10, 11]] := rfl
  have hn0_14 : isNormCNF [[6], [13], [7, 8], [10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 14], [7, 8], [10, 11], [13, 14], [6, 7, 11, 13]] 14 true = [[7, 8], [10, 11], [6, 7, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[7, 8], [10, 11], [6, 7, 11, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_240) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_W5_rim_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_240) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km4 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_240) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_233) (fg_km4 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_233) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_240) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km4 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_240) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km6 hn hn1_6 hr1_6 hr1_13 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_229 rfl (le_of_ble rfl) s_W5_rim_p_231)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_240) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221) (fg_km6 hn hn1_6 hr1_6 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_239 rfl (le_of_ble rfl) s_W5_rim_p_221) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km3 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km2_d1 hn hr1_8 rfl (le_of_ble rfl) s_W5_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km3 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_219)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_219)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km3 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_219) (fg_km2_d2 hn hn1_7 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_233) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_W5_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km3 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_235)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_235) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km1_d1 hn hr1_10 rfl (le_of_ble rfl) s_W5_rim_p_233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_233) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_233)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_233) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_233) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_W5_rim_p_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_223) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km5 hn hn0_14 hr1_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_229 rfl (le_of_ble rfl) s_W5_rim_p_231) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_W5_rim_p_221)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_W5_rim_p_242 : FcLB (evalCNF [[7, 8], [10, 11], [13, 14], [1, 6, 14], [6, 7, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_241

theorem s_W5_rim_p_243 : FcLB (evalCNF [[1, 14], [7, 13], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_244 : FcLB (evalCNF [[1, 14], [10, 12], [12, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_W5_rim_p_245 : FcLB (evalCNF [[14], [7, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_139

theorem s_W5_rim_p_246 : FcLB (evalCNF [[1, 14], [7, 13]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_245

theorem s_W5_rim_p_247 : FcLB (evalCNF [[12], [1, 14], [7, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_246

theorem s_W5_rim_p_248 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_224

theorem s_W5_rim_p_249 : FcLB (evalCNF [[14], [10, 12]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_W5_rim_p_248

end FcKernel.Certs
