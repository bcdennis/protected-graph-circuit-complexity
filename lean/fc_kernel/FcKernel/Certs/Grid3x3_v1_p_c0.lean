import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Grid3x3_v1_p_0 : FcLB (evalCNF [[0, 8], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_1 : FcLB (evalCNF [[10, 13], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_2 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Grid3x3_v1_p_3 : FcLB (evalCNF [[0, 8]]) 1 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_2

theorem s_Grid3x3_v1_p_4 : FcLB (evalCNF [[11], [0, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_3

theorem s_Grid3x3_v1_p_5 : FcLB (evalCNF [[0, 8], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_4

theorem s_Grid3x3_v1_p_6 : FcLB (evalCNF [[10], [0, 8], [11, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_5

theorem s_Grid3x3_v1_p_7 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Grid3x3_v1_p_8 : FcLB (evalCNF [[10, 13]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_7

theorem s_Grid3x3_v1_p_9 : FcLB (evalCNF [[11], [10, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_8

theorem s_Grid3x3_v1_p_10 : FcLB (evalCNF [[10, 13], [11, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_9

theorem s_Grid3x3_v1_p_11 : FcLB (evalCNF [[8], [10, 13], [11, 15]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_10

theorem s_Grid3x3_v1_p_12 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_Grid3x3_v1_p_13 : FcLB (evalCNF [[11, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_12

theorem s_Grid3x3_v1_p_14 : FcLB (evalCNF [[8], [11, 15]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_13

theorem s_Grid3x3_v1_p_15 : FcLB (evalCNF [[8], [10], [11, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_14

theorem s_Grid3x3_v1_p_16 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_0 s_Grid3x3_v1_p_1 s_Grid3x3_v1_p_6 s_Grid3x3_v1_p_11 s_Grid3x3_v1_p_15

theorem s_Grid3x3_v1_p_17 : FcLB (evalCNF [[0, 8], [11, 15], [8, 10, 11], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_16

theorem s_Grid3x3_v1_p_18 : FcLB (evalCNF [[0, 8], [11, 15], [12, 14], [8, 10, 11], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_17

theorem s_Grid3x3_v1_p_19 : FcLB (evalCNF [[10, 13], [11, 15], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_20 : FcLB (evalCNF [[8], [10, 13], [11, 15], [13, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_19

theorem s_Grid3x3_v1_p_21 : FcLB (evalCNF [[10, 13], [11, 15], [13, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_22 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [13, 15], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_20 s_Grid3x3_v1_p_21

theorem s_Grid3x3_v1_p_23 : FcLB (evalCNF [[0, 8], [10, 13], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_24 : FcLB (evalCNF [[10, 13], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_25 : FcLB (evalCNF [[10], [0, 8]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_3

theorem s_Grid3x3_v1_p_26 : FcLB (evalCNF [[0, 8], [10, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_25

theorem s_Grid3x3_v1_p_27 : FcLB (evalCNF [[11], [0, 8], [10, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_26

theorem s_Grid3x3_v1_p_28 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Grid3x3_v1_p_29 : FcLB (evalCNF [[11, 15]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_28

theorem s_Grid3x3_v1_p_30 : FcLB (evalCNF [[10], [11, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_29

theorem s_Grid3x3_v1_p_31 : FcLB (evalCNF [[10, 13], [11, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_30

theorem s_Grid3x3_v1_p_32 : FcLB (evalCNF [[8], [10, 13], [11, 15]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_31

theorem s_Grid3x3_v1_p_33 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Grid3x3_v1_p_34 : FcLB (evalCNF [[10, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_33

theorem s_Grid3x3_v1_p_35 : FcLB (evalCNF [[8], [10, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_34

theorem s_Grid3x3_v1_p_36 : FcLB (evalCNF [[8], [11], [10, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_35

theorem s_Grid3x3_v1_p_37 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 0) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_23 s_Grid3x3_v1_p_24 s_Grid3x3_v1_p_27 s_Grid3x3_v1_p_32 s_Grid3x3_v1_p_36

theorem s_Grid3x3_v1_p_38 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [8, 10, 11], [13, 15, 16]]) 9 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_22 s_Grid3x3_v1_p_37

theorem s_Grid3x3_v1_p_39 : FcLB (evalCNF [[0, 8], [11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_38

theorem s_Grid3x3_v1_p_40 : FcLB (evalCNF [[11, 15], [12, 14], [14, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_41 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_42 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_43 : FcLB (evalCNF [[10, 11], [10, 12], [12, 14], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_44 : FcLB (evalCNF [[10, 12], [12, 14], [14, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_45 : FcLB (evalCNF [[10, 11], [11, 15], [14, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_46 : FcLB (evalCNF [[10, 11], [11, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_47 : FcLB (evalCNF [[16], [10, 11], [11, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_46

theorem s_Grid3x3_v1_p_48 : FcLB (evalCNF [[12], [16], [10, 11], [11, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_47

theorem s_Grid3x3_v1_p_49 : FcLB (evalCNF [[14, 16], [15, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_50 : FcLB (evalCNF [[11], [14, 16], [15, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_49

theorem s_Grid3x3_v1_p_51 : FcLB (evalCNF [[11], [12], [14, 16], [15, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_50

theorem s_Grid3x3_v1_p_52 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_53 : FcLB (evalCNF [[14], [10, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_52

theorem s_Grid3x3_v1_p_54 : FcLB (evalCNF [[14], [15], [10, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_53

theorem s_Grid3x3_v1_p_55 : FcLB (evalCNF [[12, 14], [14, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_56 : FcLB (evalCNF [[10], [12, 14], [14, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_55

theorem s_Grid3x3_v1_p_57 : FcLB (evalCNF [[10], [15], [12, 14], [14, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_56

theorem s_Grid3x3_v1_p_58 : FcLB (evalCNF [[10, 12], [12, 14]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_59 : FcLB (evalCNF [[16], [10, 12], [12, 14]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_58

theorem s_Grid3x3_v1_p_60 : FcLB (evalCNF [[11], [16], [10, 12], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_59

theorem s_Grid3x3_v1_p_61 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 10 false = [[11], [12], [14, 16], [15, 16]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [14, 16], [15, 16]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 10 true = [[11, 15], [12, 14], [14, 16], [15, 16]] := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 11 false = [[10], [15], [12, 14], [14, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [15], [12, 14], [14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 11 true = [[10, 12], [12, 14], [14, 16], [15, 16]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 14], [14, 16], [15, 16]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 12 false = [[10], [14], [11, 15], [15, 16]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [11, 15], [15, 16]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 12 true = [[10, 11], [11, 15], [14, 16], [15, 16]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 15], [14, 16], [15, 16]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 14 false = [[12], [16], [10, 11], [11, 15]] := rfl
  have hn0_14 : isNormCNF [[12], [16], [10, 11], [11, 15]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 14 true = [[10, 11], [10, 12], [11, 15], [15, 16]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 15], [15, 16]] = true := rfl
  have hr0_15 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 15 false = [[11], [16], [10, 12], [12, 14]] := rfl
  have hn0_15 : isNormCNF [[11], [16], [10, 12], [12, 14]] = true := rfl
  have hr1_15 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 15 true = [[10, 11], [10, 12], [12, 14], [14, 16]] := rfl
  have hn1_15 : isNormCNF [[10, 11], [10, 12], [12, 14], [14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 16 false = [[14], [15], [10, 11], [10, 12]] := rfl
  have hn0_16 : isNormCNF [[14], [15], [10, 11], [10, 12]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 16 true = [[10, 11], [10, 12], [11, 15], [12, 14]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [11, 15], [12, 14]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_51 rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_44) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_51 rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_51 rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_51 rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_51 rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_40)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_57 rfl (le_of_ble rfl) s_Grid3x3_v1_p_44) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_44) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_44)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_48 rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_44) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_44) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_54 rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_44) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_48 rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_54 rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_48 rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_54 rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_42) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_54 rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_41)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_v1_p_62 : FcLB (evalCNF [[10, 11], [11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_61

theorem s_Grid3x3_v1_p_63 : FcLB (evalCNF [[0], [10, 11], [11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_62

theorem s_Grid3x3_v1_p_64 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_65 : FcLB (evalCNF [[16], [0, 8], [8, 11], [11, 15]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_64

theorem s_Grid3x3_v1_p_66 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_67 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15], [14, 16], [15, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_65 s_Grid3x3_v1_p_66

theorem s_Grid3x3_v1_p_68 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_67

theorem s_Grid3x3_v1_p_69 : FcLB (evalCNF [[0, 8], [11, 15], [14, 16], [8, 10, 11], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_68

theorem s_Grid3x3_v1_p_70 : FcLB (evalCNF [[12, 14], [13, 16], [14, 16], [10, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_71 : FcLB (evalCNF [[12, 13], [12, 14], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_72 : FcLB (evalCNF [[12, 14], [14, 16], [10, 12, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_71

theorem s_Grid3x3_v1_p_73 : FcLB (evalCNF [[12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_70 s_Grid3x3_v1_p_72

theorem s_Grid3x3_v1_p_74 : FcLB (evalCNF [[0], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_73

theorem s_Grid3x3_v1_p_75 : FcLB (evalCNF [[0, 8], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_74

theorem s_Grid3x3_v1_p_76 : FcLB (evalCNF [[10, 12], [12, 14], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_77 : FcLB (evalCNF [[8], [10, 12], [12, 14], [14, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_76

theorem s_Grid3x3_v1_p_78 : FcLB (evalCNF [[8, 10], [10, 12], [12, 14], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_79 : FcLB (evalCNF [[0, 8], [8, 10], [10, 12], [12, 14], [14, 16]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_77 s_Grid3x3_v1_p_78

theorem s_Grid3x3_v1_p_80 : FcLB (evalCNF [[0, 8], [10, 12], [12, 14], [14, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_79

theorem s_Grid3x3_v1_p_81 : FcLB (evalCNF [[0, 8], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_80

theorem s_Grid3x3_v1_p_82 : FcLB (evalCNF [[12, 13], [12, 14], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_83 : FcLB (evalCNF [[15], [12, 13], [12, 14], [14, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_82

theorem s_Grid3x3_v1_p_84 : FcLB (evalCNF [[12, 13], [12, 14], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_85 : FcLB (evalCNF [[11, 15], [12, 13], [12, 14], [14, 16], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_83 s_Grid3x3_v1_p_84

theorem s_Grid3x3_v1_p_86 : FcLB (evalCNF [[8], [11, 15], [12, 13], [12, 14], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_85

theorem s_Grid3x3_v1_p_87 : FcLB (evalCNF [[8, 11], [11, 15], [12, 13], [12, 14], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_85

theorem s_Grid3x3_v1_p_88 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15], [12, 13], [12, 14], [14, 16], [13, 15, 16]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_86 s_Grid3x3_v1_p_87

theorem s_Grid3x3_v1_p_89 : FcLB (evalCNF [[11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_62

theorem s_Grid3x3_v1_p_90 : FcLB (evalCNF [[10, 11], [11, 15], [13, 15], [10, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_91 : FcLB (evalCNF [[10, 13], [11, 15], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_92 : FcLB (evalCNF [[11, 15], [13, 15], [10, 12, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_91

theorem s_Grid3x3_v1_p_93 : FcLB (evalCNF [[11, 15], [13, 15], [8, 10, 11], [10, 12, 13]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_90 s_Grid3x3_v1_p_92

theorem s_Grid3x3_v1_p_94 : FcLB (evalCNF [[0, 8], [11, 15], [13, 15], [8, 10, 11], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_93

theorem s_Grid3x3_v1_p_95 : FcLB (evalCNF [[14], [0, 8], [11, 15], [13, 15], [8, 10, 11], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_94

theorem s_Grid3x3_v1_p_96 : FcLB (evalCNF [[0, 8], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_97 : FcLB (evalCNF [[14], [0, 8], [8, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_96

theorem s_Grid3x3_v1_p_98 : FcLB (evalCNF [[0, 8], [8, 10], [10, 12], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_99 : FcLB (evalCNF [[0, 8], [8, 10], [10, 12], [12, 14], [14, 16]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_97 s_Grid3x3_v1_p_98

theorem s_Grid3x3_v1_p_100 : FcLB (evalCNF [[0, 8], [8, 10], [12, 14], [14, 16], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_99

theorem s_Grid3x3_v1_p_101 : FcLB (evalCNF [[15], [0, 8], [8, 10], [12, 14], [14, 16], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_100

theorem s_Grid3x3_v1_p_102 : FcLB (evalCNF [[14], [0, 8], [10, 13], [11, 15], [8, 10, 11], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_38

theorem s_Grid3x3_v1_p_103 : FcLB (evalCNF [[11, 15], [12, 14], [14, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_104 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_105 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_106 : FcLB (evalCNF [[10, 12], [12, 14], [14, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_107 : FcLB (evalCNF [[14, 16], [15, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_108 : FcLB (evalCNF [[12], [14, 16], [15, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_107

theorem s_Grid3x3_v1_p_109 : FcLB (evalCNF [[11], [12], [14, 16], [15, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_108

theorem s_Grid3x3_v1_p_110 : FcLB (evalCNF [[11, 15], [15, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_111 : FcLB (evalCNF [[10], [11, 15], [15, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_110

theorem s_Grid3x3_v1_p_112 : FcLB (evalCNF [[10], [14], [11, 15], [15, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_111

theorem s_Grid3x3_v1_p_113 : FcLB (evalCNF [[10, 11], [10, 12]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_114 : FcLB (evalCNF [[15], [10, 11], [10, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_113

theorem s_Grid3x3_v1_p_115 : FcLB (evalCNF [[14], [15], [10, 11], [10, 12]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_114

theorem s_Grid3x3_v1_p_116 : FcLB (evalCNF [[10, 11], [11, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_v1_p_117 : FcLB (evalCNF [[12], [10, 11], [11, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_116

theorem s_Grid3x3_v1_p_118 : FcLB (evalCNF [[12], [16], [10, 11], [11, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_117

theorem s_Grid3x3_v1_p_119 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 10 false = [[11], [12], [14, 16], [15, 16]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [14, 16], [15, 16]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 10 true = [[11, 15], [12, 14], [14, 16], [15, 16]] := rfl
  have hn1_10 : isNormCNF [[11, 15], [12, 14], [14, 16], [15, 16]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 11 false = [[10], [15], [12, 14], [14, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [15], [12, 14], [14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 11 true = [[10, 12], [12, 14], [14, 16], [15, 16]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 14], [14, 16], [15, 16]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 12 false = [[10], [14], [11, 15], [15, 16]] := rfl
  have hn0_12 : isNormCNF [[10], [14], [11, 15], [15, 16]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 12 true = [[10, 11], [11, 15], [14, 16], [15, 16]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 15], [14, 16], [15, 16]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 14 false = [[12], [16], [10, 11], [11, 15]] := rfl
  have hn0_14 : isNormCNF [[12], [16], [10, 11], [11, 15]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 14 true = [[10, 11], [10, 12], [11, 15], [15, 16]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 15], [15, 16]] = true := rfl
  have hr0_15 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 15 false = [[11], [16], [10, 12], [12, 14]] := rfl
  have hn0_15 : isNormCNF [[11], [16], [10, 12], [12, 14]] = true := rfl
  have hr1_15 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 15 true = [[10, 11], [10, 12], [12, 14], [14, 16]] := rfl
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 16 false = [[14], [15], [10, 11], [10, 12]] := rfl
  have hn0_16 : isNormCNF [[14], [15], [10, 11], [10, 12]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16]] 16 true = [[10, 11], [10, 12], [11, 15], [12, 14]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [11, 15], [12, 14]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_109 rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_106) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_112 rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_109 rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_109 rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_105) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_103)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_112 rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_106) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_118 rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_106) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_106) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_115 rfl (le_of_ble rfl) s_Grid3x3_v1_p_105) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_105) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_106) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_105)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_112 rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_112 rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_105) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_45)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_118 rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_105) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_104)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_60 rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_105) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_43)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_v1_p_120 : FcLB (evalCNF [[10, 12], [11, 15], [12, 14], [14, 16], [15, 16], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_119

theorem s_Grid3x3_v1_p_121 : FcLB (evalCNF [[0, 8], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_120

theorem s_Grid3x3_v1_p_122 : FcLB (evalCNF [[11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_73

theorem s_Grid3x3_v1_p_123 : FcLB (evalCNF [[8], [11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_122

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_v1_p_124 : FcLB (evalCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 12 :=
  have hn : isNormCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_0 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 0 false = [[8], [11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] := rfl
  have hn0_0 : isNormCNF [[8], [11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr1_0 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 0 true = [[11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_0 : isNormCNF [[11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_8 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 8 false = [[0], [10, 11], [11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] := rfl
  have hr1_8 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 8 true = [[11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_8 : isNormCNF [[11, 15], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_10 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 10 false = [[0, 8], [8, 11], [11, 15], [12, 13], [12, 14], [14, 16], [13, 15, 16]] := rfl
  have hn0_10 : isNormCNF [[0, 8], [8, 11], [11, 15], [12, 13], [12, 14], [14, 16], [13, 15, 16]] = true := rfl
  have hr1_10 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 10 true = [[0, 8], [11, 15], [12, 14], [14, 16], [13, 15, 16]] := rfl
  have hn1_10 : isNormCNF [[0, 8], [11, 15], [12, 14], [14, 16], [13, 15, 16]] = true := rfl
  have hr0_11 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 11 false = [[15], [0, 8], [8, 10], [12, 14], [14, 16], [10, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[15], [0, 8], [8, 10], [12, 14], [14, 16], [10, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 11 true = [[0, 8], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_11 : isNormCNF [[0, 8], [12, 14], [14, 16], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_12 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 12 false = [[14], [0, 8], [10, 13], [11, 15], [8, 10, 11], [13, 15, 16]] := rfl
  have hn0_12 : isNormCNF [[14], [0, 8], [10, 13], [11, 15], [8, 10, 11], [13, 15, 16]] = true := rfl
  have hr1_12 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 12 true = [[0, 8], [11, 15], [14, 16], [8, 10, 11], [13, 15, 16]] := rfl
  have hn1_12 : isNormCNF [[0, 8], [11, 15], [14, 16], [8, 10, 11], [13, 15, 16]] = true := rfl
  have hr0_13 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 13 false = [[0, 8], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16], [8, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[0, 8], [10, 12], [11, 15], [12, 14], [14, 16], [15, 16], [8, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 13 true = [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 14 false = [[12], [16], [0, 8], [11, 15], [8, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[12], [16], [0, 8], [11, 15], [8, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 14 true = [[0, 8], [11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] := rfl
  have hn1_14 : isNormCNF [[0, 8], [11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]] = true := rfl
  have hr0_15 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 15 false = [[11], [0, 8], [12, 14], [13, 16], [14, 16], [10, 12, 13]] := rfl
  have hn0_15 : isNormCNF [[11], [0, 8], [12, 14], [13, 16], [14, 16], [10, 12, 13]] = true := rfl
  have hr1_15 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 15 true = [[0, 8], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13]] := rfl
  have hn1_15 : isNormCNF [[0, 8], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13]] = true := rfl
  have hr0_16 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 16 false = [[14], [0, 8], [11, 15], [13, 15], [8, 10, 11], [10, 12, 13]] := rfl
  have hn0_16 : isNormCNF [[14], [0, 8], [11, 15], [13, 15], [8, 10, 11], [10, 12, 13]] = true := rfl
  have hr1_16 : restrictCNF [[0, 8], [11, 15], [12, 14], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]] 16 true = [[0, 8], [11, 15], [12, 14], [8, 10, 11], [10, 12, 13]] := rfl
  have hn1_16 : isNormCNF [[0, 8], [11, 15], [12, 14], [8, 10, 11], [10, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 8, 10, 11, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_123) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_89)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_101) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km3 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km3 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_63) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_101) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km3 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_88) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_101) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_75)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_101) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_75) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_101) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_101) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_75) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_75)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_102) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_69)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_13 rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39) (fg_km4 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km3 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_121) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_81)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_81) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_39)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_95) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_18)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_v1_p_125 : FcLB (evalCNF [[0, 8], [12, 14], [14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_124

theorem s_Grid3x3_v1_p_126 : FcLB (evalCNF [[5, 15], [10, 13], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_127 : FcLB (evalCNF [[5, 15], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_128 : FcLB (evalCNF [[15], [10, 13]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_8

theorem s_Grid3x3_v1_p_129 : FcLB (evalCNF [[5, 15], [10, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_128

theorem s_Grid3x3_v1_p_130 : FcLB (evalCNF [[16], [5, 15], [10, 13]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_129

theorem s_Grid3x3_v1_p_131 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Grid3x3_v1_p_132 : FcLB (evalCNF [[14, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_131

theorem s_Grid3x3_v1_p_133 : FcLB (evalCNF [[15], [14, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_132

theorem s_Grid3x3_v1_p_134 : FcLB (evalCNF [[5, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_133

theorem s_Grid3x3_v1_p_135 : FcLB (evalCNF [[13], [5, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_134

theorem s_Grid3x3_v1_p_136 : FcLB (evalCNF [[5, 15]]) 1 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_28

theorem s_Grid3x3_v1_p_137 : FcLB (evalCNF [[13], [5, 15]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_136

theorem s_Grid3x3_v1_p_138 : FcLB (evalCNF [[13], [16], [5, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_137

theorem s_Grid3x3_v1_p_139 : FcLB (evalCNF [[5, 15], [10, 13], [14, 16], [13, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 14) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_126 s_Grid3x3_v1_p_127 s_Grid3x3_v1_p_130 s_Grid3x3_v1_p_135 s_Grid3x3_v1_p_138

theorem s_Grid3x3_v1_p_140 : FcLB (evalCNF [[8], [5, 15], [10, 13], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_139

theorem s_Grid3x3_v1_p_141 : FcLB (evalCNF [[5, 15], [8, 10], [10, 13], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_139

theorem s_Grid3x3_v1_p_142 : FcLB (evalCNF [[0, 8], [5, 15], [8, 10], [10, 13], [14, 16], [13, 15, 16]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_140 s_Grid3x3_v1_p_141

theorem s_Grid3x3_v1_p_143 : FcLB (evalCNF [[0, 8], [5, 15], [8, 10], [14, 16], [10, 12, 13], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_142

theorem s_Grid3x3_v1_p_144 : FcLB (evalCNF [[11, 15], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_145 : FcLB (evalCNF [[12, 13], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_146 : FcLB (evalCNF [[16], [11, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_29

theorem s_Grid3x3_v1_p_147 : FcLB (evalCNF [[11, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_146

theorem s_Grid3x3_v1_p_148 : FcLB (evalCNF [[13], [11, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_147

theorem s_Grid3x3_v1_p_149 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_Grid3x3_v1_p_150 : FcLB (evalCNF [[12, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_149

theorem s_Grid3x3_v1_p_151 : FcLB (evalCNF [[16], [12, 13]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_150

theorem s_Grid3x3_v1_p_152 : FcLB (evalCNF [[12, 13], [14, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_151

theorem s_Grid3x3_v1_p_153 : FcLB (evalCNF [[15], [12, 13], [14, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_152

theorem s_Grid3x3_v1_p_154 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_Grid3x3_v1_p_155 : FcLB (evalCNF [[14, 16]]) 1 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_154

theorem s_Grid3x3_v1_p_156 : FcLB (evalCNF [[15], [14, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_155

theorem s_Grid3x3_v1_p_157 : FcLB (evalCNF [[13], [15], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_156

theorem s_Grid3x3_v1_p_158 : FcLB (evalCNF [[11, 15], [12, 13], [14, 16], [13, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_144 s_Grid3x3_v1_p_145 s_Grid3x3_v1_p_148 s_Grid3x3_v1_p_153 s_Grid3x3_v1_p_157

theorem s_Grid3x3_v1_p_159 : FcLB (evalCNF [[8], [11, 15], [12, 13], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_158

theorem s_Grid3x3_v1_p_160 : FcLB (evalCNF [[8, 11], [11, 15], [12, 13], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_158

theorem s_Grid3x3_v1_p_161 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15], [12, 13], [14, 16], [13, 15, 16]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_159 s_Grid3x3_v1_p_160

theorem s_Grid3x3_v1_p_162 : FcLB (evalCNF [[0, 8], [8, 11], [12, 13], [14, 16], [5, 11, 15], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_161

theorem s_Grid3x3_v1_p_163 : FcLB (evalCNF [[0, 8], [11, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_164 : FcLB (evalCNF [[0, 8], [10, 12], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_165 : FcLB (evalCNF [[0, 8], [11, 15]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_14

theorem s_Grid3x3_v1_p_166 : FcLB (evalCNF [[10], [0, 8], [11, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_165

theorem s_Grid3x3_v1_p_167 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_149

theorem s_Grid3x3_v1_p_168 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_167

theorem s_Grid3x3_v1_p_169 : FcLB (evalCNF [[0, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_168

theorem s_Grid3x3_v1_p_170 : FcLB (evalCNF [[11], [0, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_169

theorem s_Grid3x3_v1_p_171 : FcLB (evalCNF [[10], [11], [0, 8]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_4

theorem s_Grid3x3_v1_p_172 : FcLB (evalCNF [[0, 8], [10, 12], [11, 15], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 12) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_163 s_Grid3x3_v1_p_164 s_Grid3x3_v1_p_166 s_Grid3x3_v1_p_170 s_Grid3x3_v1_p_171

theorem s_Grid3x3_v1_p_173 : FcLB (evalCNF [[16], [0, 8], [10, 12], [11, 15], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_172

theorem s_Grid3x3_v1_p_174 : FcLB (evalCNF [[0, 8], [10, 12], [11, 15], [15, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_172

theorem s_Grid3x3_v1_p_175 : FcLB (evalCNF [[0, 8], [10, 12], [11, 15], [14, 16], [15, 16], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_173 s_Grid3x3_v1_p_174

theorem s_Grid3x3_v1_p_176 : FcLB (evalCNF [[0, 8], [10, 12], [14, 16], [15, 16], [5, 11, 15], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_175

theorem s_Grid3x3_v1_p_177 : FcLB (evalCNF [[0, 8], [10, 13], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_178 : FcLB (evalCNF [[0, 8], [5, 11], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_179 : FcLB (evalCNF [[0, 8], [10, 13]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_35

theorem s_Grid3x3_v1_p_180 : FcLB (evalCNF [[11], [0, 8], [10, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_179

theorem s_Grid3x3_v1_p_181 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_Grid3x3_v1_p_182 : FcLB (evalCNF [[5, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_181

theorem s_Grid3x3_v1_p_183 : FcLB (evalCNF [[8], [5, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_182

theorem s_Grid3x3_v1_p_184 : FcLB (evalCNF [[0, 8], [5, 11]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_183

theorem s_Grid3x3_v1_p_185 : FcLB (evalCNF [[10], [0, 8], [5, 11]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_184

theorem s_Grid3x3_v1_p_186 : FcLB (evalCNF [[10], [11], [0, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_25

theorem s_Grid3x3_v1_p_187 : FcLB (evalCNF [[0, 8], [5, 11], [10, 13], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_177 s_Grid3x3_v1_p_178 s_Grid3x3_v1_p_180 s_Grid3x3_v1_p_185 s_Grid3x3_v1_p_186

theorem s_Grid3x3_v1_p_188 : FcLB (evalCNF [[16], [0, 8], [5, 11], [10, 13], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_187

theorem s_Grid3x3_v1_p_189 : FcLB (evalCNF [[0, 8], [5, 11], [10, 13], [13, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_187

theorem s_Grid3x3_v1_p_190 : FcLB (evalCNF [[0, 8], [5, 11], [10, 13], [13, 16], [14, 16], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_188 s_Grid3x3_v1_p_189

theorem s_Grid3x3_v1_p_191 : FcLB (evalCNF [[0, 8], [5, 11], [13, 16], [14, 16], [8, 10, 11], [10, 12, 13]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_190

theorem s_Grid3x3_v1_p_192 : FcLB (evalCNF [[10, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_33

theorem s_Grid3x3_v1_p_193 : FcLB (evalCNF [[8], [10, 12]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_192

theorem s_Grid3x3_v1_p_194 : FcLB (evalCNF [[0, 8], [10, 12]]) 3 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_193

theorem s_Grid3x3_v1_p_195 : FcLB (evalCNF [[11], [0, 8], [10, 12]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_194

theorem s_Grid3x3_v1_p_196 : FcLB (evalCNF [[0, 8], [5, 11], [10, 12], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 5) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_164 s_Grid3x3_v1_p_178 s_Grid3x3_v1_p_195 s_Grid3x3_v1_p_185 s_Grid3x3_v1_p_186

theorem s_Grid3x3_v1_p_197 : FcLB (evalCNF [[0, 8], [10, 12], [5, 11, 15], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_196

theorem s_Grid3x3_v1_p_198 : FcLB (evalCNF [[0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_197

theorem s_Grid3x3_v1_p_199 : FcLB (evalCNF [[10, 11], [13, 15], [10, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_200 : FcLB (evalCNF [[10, 11], [13, 15], [5, 11, 15], [10, 12, 13]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_90 s_Grid3x3_v1_p_199

theorem s_Grid3x3_v1_p_201 : FcLB (evalCNF [[13, 15], [5, 11, 15], [8, 10, 11], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_200

theorem s_Grid3x3_v1_p_202 : FcLB (evalCNF [[0, 8], [13, 15], [5, 11, 15], [8, 10, 11], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_201

theorem s_Grid3x3_v1_p_203 : FcLB (evalCNF [[14], [0, 8], [13, 15], [5, 11, 15], [8, 10, 11], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_202

theorem s_Grid3x3_v1_p_204 : FcLB (evalCNF [[11, 15], [14, 16], [15, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_205 : FcLB (evalCNF [[8], [11, 15], [14, 16], [15, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_204

theorem s_Grid3x3_v1_p_206 : FcLB (evalCNF [[8, 11], [11, 15], [14, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_207 : FcLB (evalCNF [[0, 8], [8, 11], [11, 15], [14, 16], [15, 16]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_205 s_Grid3x3_v1_p_206

theorem s_Grid3x3_v1_p_208 : FcLB (evalCNF [[0, 8], [11, 15], [14, 16], [15, 16], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_207

theorem s_Grid3x3_v1_p_209 : FcLB (evalCNF [[0, 8], [11, 15], [14, 16], [8, 10, 11], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_208

theorem s_Grid3x3_v1_p_210 : FcLB (evalCNF [[0, 8], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_209

theorem s_Grid3x3_v1_p_211 : FcLB (evalCNF [[8], [10, 13], [11, 15], [13, 15]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_91

theorem s_Grid3x3_v1_p_212 : FcLB (evalCNF [[10, 13], [11, 15], [13, 15], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_213 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [13, 15], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_211 s_Grid3x3_v1_p_212

theorem s_Grid3x3_v1_p_214 : FcLB (evalCNF [[0, 8], [10, 13], [11, 15], [8, 10, 11], [13, 15, 16]]) 9 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_213 s_Grid3x3_v1_p_16

theorem s_Grid3x3_v1_p_215 : FcLB (evalCNF [[0, 8], [10, 13], [5, 11, 15], [8, 10, 11], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_214

theorem s_Grid3x3_v1_p_216 : FcLB (evalCNF [[0, 8], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_215

theorem s_Grid3x3_v1_p_217 : FcLB (evalCNF [[0, 8], [8, 10], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_218 : FcLB (evalCNF [[16], [0, 8], [8, 10], [10, 13]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_217

theorem s_Grid3x3_v1_p_219 : FcLB (evalCNF [[0, 8], [8, 10], [10, 13], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_220 : FcLB (evalCNF [[0, 8], [8, 10], [10, 13], [13, 16], [14, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_218 s_Grid3x3_v1_p_219

theorem s_Grid3x3_v1_p_221 : FcLB (evalCNF [[0, 8], [8, 10], [10, 13], [14, 16], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_220

theorem s_Grid3x3_v1_p_222 : FcLB (evalCNF [[0, 8], [10, 13], [14, 16], [8, 10, 11], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_221

theorem s_Grid3x3_v1_p_223 : FcLB (evalCNF [[0, 8], [14, 16], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_222

theorem s_Grid3x3_v1_p_224 : FcLB (evalCNF [[10, 11], [10, 13], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_225 : FcLB (evalCNF [[16], [10, 11], [10, 13], [11, 15]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_224

theorem s_Grid3x3_v1_p_226 : FcLB (evalCNF [[10, 11], [10, 13], [11, 15], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_227 : FcLB (evalCNF [[10, 11], [10, 13], [11, 15], [14, 16], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_225 s_Grid3x3_v1_p_226

theorem s_Grid3x3_v1_p_228 : FcLB (evalCNF [[11, 15], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_229 : FcLB (evalCNF [[10, 13], [11, 15], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_230 : FcLB (evalCNF [[11, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_156

theorem s_Grid3x3_v1_p_231 : FcLB (evalCNF [[13], [11, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_230

theorem s_Grid3x3_v1_p_232 : FcLB (evalCNF [[15], [10, 13]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_34

theorem s_Grid3x3_v1_p_233 : FcLB (evalCNF [[10, 13], [11, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_232

theorem s_Grid3x3_v1_p_234 : FcLB (evalCNF [[16], [10, 13], [11, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_233

theorem s_Grid3x3_v1_p_235 : FcLB (evalCNF [[13], [16], [11, 15]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_146

theorem s_Grid3x3_v1_p_236 : FcLB (evalCNF [[10, 13], [11, 15], [14, 16], [13, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_v1_p_228 s_Grid3x3_v1_p_229 s_Grid3x3_v1_p_231 s_Grid3x3_v1_p_234 s_Grid3x3_v1_p_235

theorem s_Grid3x3_v1_p_237 : FcLB (evalCNF [[10, 13], [11, 15], [14, 16], [8, 10, 11], [13, 15, 16]]) 9 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_227 s_Grid3x3_v1_p_236

theorem s_Grid3x3_v1_p_238 : FcLB (evalCNF [[10, 13], [14, 16], [5, 11, 15], [8, 10, 11], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_237

theorem s_Grid3x3_v1_p_239 : FcLB (evalCNF [[14, 16], [5, 11, 15], [8, 10, 11], [10, 12, 13], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_238

theorem s_Grid3x3_v1_p_240 : FcLB (evalCNF [[10, 11], [11, 15], [13, 15], [10, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_241 : FcLB (evalCNF [[10, 11], [13, 15], [10, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_242 : FcLB (evalCNF [[10, 11], [13, 15], [5, 11, 15], [10, 12, 13]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_v1_p_240 s_Grid3x3_v1_p_241

theorem s_Grid3x3_v1_p_243 : FcLB (evalCNF [[10, 11], [5, 11, 15], [10, 12, 13], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_242

theorem s_Grid3x3_v1_p_244 : FcLB (evalCNF [[10, 11], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_243

theorem s_Grid3x3_v1_p_245 : FcLB (evalCNF [[0], [10, 11], [14, 16], [5, 11, 15], [10, 12, 13], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_244

theorem s_Grid3x3_v1_p_246 : FcLB (evalCNF [[10, 13], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_247 : FcLB (evalCNF [[5, 15], [14, 16], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_v1_p_248 : FcLB (evalCNF [[16], [10, 13]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_8

theorem s_Grid3x3_v1_p_249 : FcLB (evalCNF [[10, 13], [14, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_v1_p_248

end FcKernel.Certs
