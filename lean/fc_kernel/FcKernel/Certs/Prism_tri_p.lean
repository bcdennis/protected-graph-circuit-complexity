import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Prism_tri_p_0 : FcLB (evalCNF [[7, 12], [7, 13], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_1 : FcLB (evalCNF [[7, 12], [7, 13], [9, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_2 : FcLB (evalCNF [[7, 12], [7, 13], [9, 10, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_1

theorem s_Prism_tri_p_3 : FcLB (evalCNF [[7, 12], [7, 13], [8, 9, 12], [9, 10, 13]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_0 s_Prism_tri_p_2

theorem s_Prism_tri_p_4 : FcLB (evalCNF [[11], [7, 12], [7, 13], [8, 9, 12], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_3

theorem s_Prism_tri_p_5 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Prism_tri_p_6 : FcLB (evalCNF [[9], [10]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_5

theorem s_Prism_tri_p_7 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Prism_tri_p_8 : FcLB (evalCNF [[9, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_7

theorem s_Prism_tri_p_9 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Prism_tri_p_10 : FcLB (evalCNF [[8], [10]]) 1 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_9

theorem s_Prism_tri_p_11 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Prism_tri_p_12 : FcLB (evalCNF [[8, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_11

theorem s_Prism_tri_p_13 : FcLB (evalCNF [[8, 9], [8, 10], [9, 10]]) 4 :=
  have hn : isNormCNF [[8, 9], [8, 10], [9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 10], [9, 10]] 8 false = [[9], [10]] := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 10], [9, 10]] 8 true = [[9, 10]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 10], [9, 10]] 9 false = [[8], [10]] := rfl
  have hn0_9 : isNormCNF [[8], [10]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 10], [9, 10]] 9 true = [[8, 10]] := rfl
  have hn1_9 : isNormCNF [[8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 10], [9, 10]] 10 false = [[8], [9]] := rfl
  have hn0_10 : isNormCNF [[8], [9]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 10], [9, 10]] 10 true = [[8, 9]] := rfl
  have hn1_10 : isNormCNF [[8, 9]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_6) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_6) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_8) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_8)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_6) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_6) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_8) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_8)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_10) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_10) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_12) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_12)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_Prism_tri_p_14 : FcLB (evalCNF [[8, 9], [8, 10], [9, 10, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_13

theorem s_Prism_tri_p_15 : FcLB (evalCNF [[8, 10], [8, 9, 12], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_14

theorem s_Prism_tri_p_16 : FcLB (evalCNF [[8, 9, 12], [8, 10, 11], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_15

theorem s_Prism_tri_p_17 : FcLB (evalCNF [[7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_16

theorem s_Prism_tri_p_18 : FcLB (evalCNF [[6, 11], [6, 12], [8, 12], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_19 : FcLB (evalCNF [[6, 11], [6, 12], [8, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_20 : FcLB (evalCNF [[6, 11], [6, 12], [8, 10, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_19

theorem s_Prism_tri_p_21 : FcLB (evalCNF [[6, 11], [6, 12], [8, 9, 12], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_18 s_Prism_tri_p_20

theorem s_Prism_tri_p_22 : FcLB (evalCNF [[13], [6, 11], [6, 12], [8, 9, 12], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_21

theorem s_Prism_tri_p_23 : FcLB (evalCNF [[6, 11], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_16

theorem s_Prism_tri_p_24 : FcLB (evalCNF [[11], [7, 12], [7, 13], [9, 12], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_0

theorem s_Prism_tri_p_25 : FcLB (evalCNF [[9, 12], [10, 11], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_26 : FcLB (evalCNF [[7, 13], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_27 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Prism_tri_p_28 : FcLB (evalCNF [[9, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_27

theorem s_Prism_tri_p_29 : FcLB (evalCNF [[10], [9, 12]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_28

theorem s_Prism_tri_p_30 : FcLB (evalCNF [[9, 12], [10, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_29

theorem s_Prism_tri_p_31 : FcLB (evalCNF [[13], [9, 12], [10, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_30

theorem s_Prism_tri_p_32 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Prism_tri_p_33 : FcLB (evalCNF [[7, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_32

theorem s_Prism_tri_p_34 : FcLB (evalCNF [[9], [7, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_33

theorem s_Prism_tri_p_35 : FcLB (evalCNF [[7, 13], [9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_34

theorem s_Prism_tri_p_36 : FcLB (evalCNF [[10], [7, 13], [9, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_35

theorem s_Prism_tri_p_37 : FcLB (evalCNF [[13], [9, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_28

theorem s_Prism_tri_p_38 : FcLB (evalCNF [[10], [13], [9, 12]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_37

theorem s_Prism_tri_p_39 : FcLB (evalCNF [[7, 13], [9, 12], [10, 11], [9, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_25 s_Prism_tri_p_26 s_Prism_tri_p_31 s_Prism_tri_p_36 s_Prism_tri_p_38

theorem s_Prism_tri_p_40 : FcLB (evalCNF [[6, 11], [6, 12], [9, 12], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_41 : FcLB (evalCNF [[13], [6, 11], [6, 12], [9, 12], [10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_40

theorem s_Prism_tri_p_42 : FcLB (evalCNF [[6, 11], [9, 12], [10, 11], [9, 10, 13]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_43 : FcLB (evalCNF [[6, 11], [7, 13], [10, 11], [10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_44 : FcLB (evalCNF [[12], [6, 11], [7, 13], [10, 11], [10, 13]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_43

theorem s_Prism_tri_p_45 : FcLB (evalCNF [[6, 11], [7, 13], [10, 11], [6, 7, 12]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_46 : FcLB (evalCNF [[7, 13], [9, 12], [9, 13], [6, 7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_47 : FcLB (evalCNF [[11], [7, 13], [9, 12], [9, 13], [6, 7, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_46

theorem s_Prism_tri_p_48 : FcLB (evalCNF [[6, 11], [7, 13], [6, 7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_49 : FcLB (evalCNF [[7, 13], [9, 12], [6, 7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_50 : FcLB (evalCNF [[6], [7, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_33

theorem s_Prism_tri_p_51 : FcLB (evalCNF [[6, 11], [7, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_50

theorem s_Prism_tri_p_52 : FcLB (evalCNF [[12], [6, 11], [7, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_51

theorem s_Prism_tri_p_53 : FcLB (evalCNF [[6], [7, 13], [9, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_35

theorem s_Prism_tri_p_54 : FcLB (evalCNF [[12], [7, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_33

theorem s_Prism_tri_p_55 : FcLB (evalCNF [[6], [12], [7, 13]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_54

theorem s_Prism_tri_p_56 : FcLB (evalCNF [[6, 11], [7, 13], [9, 12], [6, 7, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_48 s_Prism_tri_p_49 s_Prism_tri_p_52 s_Prism_tri_p_53 s_Prism_tri_p_55

theorem s_Prism_tri_p_57 : FcLB (evalCNF [[6, 7], [6, 11], [7, 13], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_58 : FcLB (evalCNF [[9], [6, 7], [6, 11], [7, 13], [10, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_57

theorem s_Prism_tri_p_59 : FcLB (evalCNF [[6, 11], [7, 13], [10, 11], [9, 10, 13]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_60 : FcLB (evalCNF [[7, 13], [9, 12], [6, 7, 12], [9, 10, 13]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_0 s_Prism_tri_p_26

theorem s_Prism_tri_p_61 : FcLB (evalCNF [[6, 11], [9, 10], [9, 12], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_62 : FcLB (evalCNF [[7], [6, 11], [9, 10], [9, 12], [10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_61

theorem s_Prism_tri_p_63 : FcLB (evalCNF [[6, 11], [9, 12], [10, 11], [6, 7, 12]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_64 : FcLB (evalCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]]) 9 :=
  have hn : isNormCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 6 false = [[11], [7, 12], [7, 13], [9, 12], [9, 10, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 6 true = [[7, 13], [9, 12], [10, 11], [9, 10, 13]] := rfl
  have hr0_7 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 7 false = [[13], [6, 11], [6, 12], [9, 12], [10, 11]] := rfl
  have hn0_7 : isNormCNF [[13], [6, 11], [6, 12], [9, 12], [10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 7 true = [[6, 11], [9, 12], [10, 11], [9, 10, 13]] := rfl
  have hn1_7 : isNormCNF [[6, 11], [9, 12], [10, 11], [9, 10, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 9 false = [[12], [6, 11], [7, 13], [10, 11], [10, 13]] := rfl
  have hn0_9 : isNormCNF [[12], [6, 11], [7, 13], [10, 11], [10, 13]] = true := rfl
  have hr1_9 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 9 true = [[6, 11], [7, 13], [10, 11], [6, 7, 12]] := rfl
  have hn1_9 : isNormCNF [[6, 11], [7, 13], [10, 11], [6, 7, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 10 false = [[11], [7, 13], [9, 12], [9, 13], [6, 7, 12]] := rfl
  have hn0_10 : isNormCNF [[11], [7, 13], [9, 12], [9, 13], [6, 7, 12]] = true := rfl
  have hr1_10 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 10 true = [[6, 11], [7, 13], [9, 12], [6, 7, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 11], [7, 13], [9, 12], [6, 7, 12]] = true := rfl
  have hr0_11 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 11 false = [[6], [10], [7, 13], [9, 12]] := rfl
  have hn0_11 : isNormCNF [[6], [10], [7, 13], [9, 12]] = true := rfl
  have hr1_11 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 11 true = [[7, 13], [9, 12], [6, 7, 12], [9, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 13], [9, 12], [6, 7, 12], [9, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 12 false = [[9], [6, 7], [6, 11], [7, 13], [10, 11]] := rfl
  have hn0_12 : isNormCNF [[9], [6, 7], [6, 11], [7, 13], [10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 12 true = [[6, 11], [7, 13], [10, 11], [9, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 11], [7, 13], [10, 11], [9, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 13 false = [[7], [6, 11], [9, 10], [9, 12], [10, 11]] := rfl
  have hn0_13 : isNormCNF [[7], [6, 11], [9, 10], [9, 12], [10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] 13 true = [[6, 11], [9, 12], [10, 11], [6, 7, 12]] := rfl
  have hn1_13 : isNormCNF [[6, 11], [9, 12], [10, 11], [6, 7, 12]] = true := rfl
  cnf_first_gate (vs := [6, 7, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_24) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_39)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_41) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_42)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_45)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_47) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_47) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_56) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_56)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_47) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_47) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_56) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_56)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_47) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_47) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_56) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_56)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_58) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_59) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_60) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_60)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_62) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_63) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_60) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_60)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_58) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_58) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_59) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_59)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_65 : FcLB (evalCNF [[7, 12], [7, 13], [8, 12], [10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_66 : FcLB (evalCNF [[11], [7, 12], [7, 13], [8, 12], [10, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_65

theorem s_Prism_tri_p_67 : FcLB (evalCNF [[7, 13], [8, 12], [10, 13], [8, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_68 : FcLB (evalCNF [[13], [6, 11], [6, 12], [8, 12], [8, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_18

theorem s_Prism_tri_p_69 : FcLB (evalCNF [[8, 12], [10, 13], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_70 : FcLB (evalCNF [[6, 11], [10, 13], [8, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_71 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_Prism_tri_p_72 : FcLB (evalCNF [[10, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_71

theorem s_Prism_tri_p_73 : FcLB (evalCNF [[8], [10, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_72

theorem s_Prism_tri_p_74 : FcLB (evalCNF [[8, 12], [10, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_73

theorem s_Prism_tri_p_75 : FcLB (evalCNF [[11], [8, 12], [10, 13]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_74

theorem s_Prism_tri_p_76 : FcLB (evalCNF [[6], [10, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_72

theorem s_Prism_tri_p_77 : FcLB (evalCNF [[6, 11], [10, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_76

theorem s_Prism_tri_p_78 : FcLB (evalCNF [[8], [6, 11], [10, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_77

theorem s_Prism_tri_p_79 : FcLB (evalCNF [[11], [10, 13]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_72

theorem s_Prism_tri_p_80 : FcLB (evalCNF [[8], [11], [10, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_79

theorem s_Prism_tri_p_81 : FcLB (evalCNF [[6, 11], [8, 12], [10, 13], [8, 10, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_69 s_Prism_tri_p_70 s_Prism_tri_p_75 s_Prism_tri_p_78 s_Prism_tri_p_80

theorem s_Prism_tri_p_82 : FcLB (evalCNF [[6, 11], [7, 13], [10, 13], [6, 7, 12]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_83 : FcLB (evalCNF [[6, 11], [8, 11], [8, 12], [6, 7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_84 : FcLB (evalCNF [[13], [6, 11], [8, 11], [8, 12], [6, 7, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_83

theorem s_Prism_tri_p_85 : FcLB (evalCNF [[7, 13], [8, 12], [6, 7, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_86 : FcLB (evalCNF [[8], [7, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_33

theorem s_Prism_tri_p_87 : FcLB (evalCNF [[7, 13], [8, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_86

theorem s_Prism_tri_p_88 : FcLB (evalCNF [[6], [7, 13], [8, 12]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_87

theorem s_Prism_tri_p_89 : FcLB (evalCNF [[6, 11], [7, 13], [8, 12], [6, 7, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_48 s_Prism_tri_p_85 s_Prism_tri_p_52 s_Prism_tri_p_88 s_Prism_tri_p_55

theorem s_Prism_tri_p_90 : FcLB (evalCNF [[7, 13], [8, 10], [8, 12], [10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_91 : FcLB (evalCNF [[6], [7, 13], [8, 10], [8, 12], [10, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_90

theorem s_Prism_tri_p_92 : FcLB (evalCNF [[7, 13], [8, 12], [10, 13], [6, 7, 12]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_93 : FcLB (evalCNF [[6, 7], [6, 11], [7, 13], [10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_94 : FcLB (evalCNF [[8], [6, 7], [6, 11], [7, 13], [10, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_93

theorem s_Prism_tri_p_95 : FcLB (evalCNF [[6, 11], [7, 13], [10, 13], [8, 10, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_96 : FcLB (evalCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]]) 9 :=
  have hn : isNormCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 6 false = [[11], [7, 12], [7, 13], [8, 12], [10, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 6 true = [[7, 13], [8, 12], [10, 13], [8, 10, 11]] := rfl
  have hr0_7 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 7 false = [[13], [6, 11], [6, 12], [8, 12], [8, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[13], [6, 11], [6, 12], [8, 12], [8, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 7 true = [[6, 11], [8, 12], [10, 13], [8, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 11], [8, 12], [10, 13], [8, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 8 false = [[12], [6, 11], [7, 13], [10, 11], [10, 13]] := rfl
  have hn0_8 : isNormCNF [[12], [6, 11], [7, 13], [10, 11], [10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 8 true = [[6, 11], [7, 13], [10, 13], [6, 7, 12]] := rfl
  have hn1_8 : isNormCNF [[6, 11], [7, 13], [10, 13], [6, 7, 12]] = true := rfl
  have hr0_10 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 10 false = [[13], [6, 11], [8, 11], [8, 12], [6, 7, 12]] := rfl
  have hn0_10 : isNormCNF [[13], [6, 11], [8, 11], [8, 12], [6, 7, 12]] = true := rfl
  have hr1_10 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 10 true = [[6, 11], [7, 13], [8, 12], [6, 7, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 11], [7, 13], [8, 12], [6, 7, 12]] = true := rfl
  have hr0_11 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 11 false = [[6], [7, 13], [8, 10], [8, 12], [10, 13]] := rfl
  have hn0_11 : isNormCNF [[6], [7, 13], [8, 10], [8, 12], [10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 11 true = [[7, 13], [8, 12], [10, 13], [6, 7, 12]] := rfl
  have hn1_11 : isNormCNF [[7, 13], [8, 12], [10, 13], [6, 7, 12]] = true := rfl
  have hr0_12 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 12 false = [[8], [6, 7], [6, 11], [7, 13], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[8], [6, 7], [6, 11], [7, 13], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 12 true = [[6, 11], [7, 13], [10, 13], [8, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[6, 11], [7, 13], [10, 13], [8, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 13 false = [[7], [10], [6, 11], [8, 12]] := rfl
  have hn0_13 : isNormCNF [[7], [10], [6, 11], [8, 12]] = true := rfl
  have hr1_13 : restrictCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] 13 true = [[6, 11], [8, 12], [6, 7, 12], [8, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 11], [8, 12], [6, 7, 12], [8, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_66) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_67)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_68) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_81)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_44) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_82)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_84) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_84) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_89) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_84) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_84) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_89) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_84) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_84) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_89) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_89)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_91) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_91) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_92) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_91) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_91) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_92) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_92)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_94) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_94) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_95) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_95)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_97 : FcLB (evalCNF [[8, 9], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Prism_tri_p_98 : FcLB (evalCNF [[11], [8, 9], [9, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_97

theorem s_Prism_tri_p_99 : FcLB (evalCNF [[7], [11], [8, 9], [9, 13]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_98

theorem s_Prism_tri_p_100 : FcLB (evalCNF [[7, 13], [8, 9], [8, 11], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_101 : FcLB (evalCNF [[6, 11], [8, 9], [8, 11], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_102 : FcLB (evalCNF [[6, 7], [6, 11], [7, 13], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_103 : FcLB (evalCNF [[6, 7], [6, 11], [7, 13], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_104 : FcLB (evalCNF [[6, 7], [7, 13], [8, 9], [9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_105 : FcLB (evalCNF [[6, 7], [6, 11], [8, 9], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_106 : FcLB (evalCNF [[8, 9], [8, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Prism_tri_p_107 : FcLB (evalCNF [[13], [8, 9], [8, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_106

theorem s_Prism_tri_p_108 : FcLB (evalCNF [[6], [13], [8, 9], [8, 11]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_107

theorem s_Prism_tri_p_109 : FcLB (evalCNF [[6, 7], [7, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Prism_tri_p_110 : FcLB (evalCNF [[11], [6, 7], [7, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_109

theorem s_Prism_tri_p_111 : FcLB (evalCNF [[9], [11], [6, 7], [7, 13]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_110

theorem s_Prism_tri_p_112 : FcLB (evalCNF [[6, 7], [6, 11]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Prism_tri_p_113 : FcLB (evalCNF [[13], [6, 7], [6, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_112

theorem s_Prism_tri_p_114 : FcLB (evalCNF [[8], [13], [6, 7], [6, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_113

theorem s_Prism_tri_p_115 : FcLB (evalCNF [[7, 13], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Prism_tri_p_116 : FcLB (evalCNF [[8], [7, 13], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_115

theorem s_Prism_tri_p_117 : FcLB (evalCNF [[6], [8], [7, 13], [9, 13]]) 4 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_116

theorem s_Prism_tri_p_118 : FcLB (evalCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]]) 8 :=
  have hn : isNormCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 6 false = [[7], [11], [8, 9], [9, 13]] := rfl
  have hn0_6 : isNormCNF [[7], [11], [8, 9], [9, 13]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 6 true = [[7, 13], [8, 9], [8, 11], [9, 13]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 7 false = [[6], [13], [8, 9], [8, 11]] := rfl
  have hn0_7 : isNormCNF [[6], [13], [8, 9], [8, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 7 true = [[6, 11], [8, 9], [8, 11], [9, 13]] := rfl
  have hn1_7 : isNormCNF [[6, 11], [8, 9], [8, 11], [9, 13]] = true := rfl
  have hr0_8 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 8 false = [[9], [11], [6, 7], [7, 13]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [6, 7], [7, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 8 true = [[6, 7], [6, 11], [7, 13], [9, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 7], [6, 11], [7, 13], [9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 9 false = [[8], [13], [6, 7], [6, 11]] := rfl
  have hn0_9 : isNormCNF [[8], [13], [6, 7], [6, 11]] = true := rfl
  have hr1_9 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 9 true = [[6, 7], [6, 11], [7, 13], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[6, 7], [6, 11], [7, 13], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 11 false = [[6], [8], [7, 13], [9, 13]] := rfl
  have hn0_11 : isNormCNF [[6], [8], [7, 13], [9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 11 true = [[6, 7], [7, 13], [8, 9], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [7, 13], [8, 9], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 13 false = [[7], [9], [6, 11], [8, 11]] := rfl
  have hn0_13 : isNormCNF [[7], [9], [6, 11], [8, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 11], [9, 13]] 13 true = [[6, 7], [6, 11], [8, 9], [8, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [6, 11], [8, 9], [8, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_7 hr0_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_99 rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km2_d2 hn hn0_6 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_99 rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_99 rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_99 rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_104) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_99 rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_105) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_100)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_108 rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_108 rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_108 rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_104) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_108 rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_105) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_101)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_111 rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_111 rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_104) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_111 rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_105) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_102)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_114 rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_104) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_114 rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_105) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_103)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_117 rfl (le_of_ble rfl) s_Prism_tri_p_104) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_105) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_104) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_104)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_119 : FcLB (evalCNF [[6, 11], [7, 13], [8, 11], [9, 13], [6, 7, 12], [8, 9, 12]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_118

theorem s_Prism_tri_p_120 : FcLB (evalCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_89

theorem s_Prism_tri_p_121 : FcLB (evalCNF [[7, 13], [8, 10], [8, 9, 12], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_15

theorem s_Prism_tri_p_122 : FcLB (evalCNF [[6], [7, 13], [8, 10], [8, 9, 12], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_121

theorem s_Prism_tri_p_123 : FcLB (evalCNF [[7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_3

theorem s_Prism_tri_p_124 : FcLB (evalCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 10, 11], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_118

theorem s_Prism_tri_p_125 : FcLB (evalCNF [[8, 10], [9, 10], [8, 9, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_13

theorem s_Prism_tri_p_126 : FcLB (evalCNF [[9, 10], [8, 9, 12], [8, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_125

theorem s_Prism_tri_p_127 : FcLB (evalCNF [[6, 11], [9, 10], [8, 9, 12], [8, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_126

theorem s_Prism_tri_p_128 : FcLB (evalCNF [[7], [6, 11], [9, 10], [8, 9, 12], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_127

theorem s_Prism_tri_p_129 : FcLB (evalCNF [[6, 11], [6, 7, 12], [8, 9, 12], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_21

theorem s_Prism_tri_p_130 : FcLB (evalCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 11 :=
  have hn : isNormCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_6 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 6 false = [[11], [7, 12], [7, 13], [8, 9, 12], [9, 10, 13]] := rfl
  have hr1_6 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 6 true = [[7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hr0_7 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 7 false = [[13], [6, 11], [6, 12], [8, 9, 12], [8, 10, 11]] := rfl
  have hn0_7 : isNormCNF [[13], [6, 11], [6, 12], [8, 9, 12], [8, 10, 11]] = true := rfl
  have hr1_7 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 7 true = [[6, 11], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_7 : isNormCNF [[6, 11], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_8 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 8 false = [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] := rfl
  have hn0_8 : isNormCNF [[6, 11], [7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 8 true = [[6, 11], [7, 13], [6, 7, 12], [9, 10, 13]] := rfl
  have hn1_8 : isNormCNF [[6, 11], [7, 13], [6, 7, 12], [9, 10, 13]] = true := rfl
  have hr0_9 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 9 false = [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[6, 11], [7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 9 true = [[6, 11], [7, 13], [6, 7, 12], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[6, 11], [7, 13], [6, 7, 12], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 10 false = [[6, 11], [7, 13], [8, 11], [9, 13], [6, 7, 12], [8, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[6, 11], [7, 13], [8, 11], [9, 13], [6, 7, 12], [8, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 10 true = [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 11 false = [[6], [7, 13], [8, 10], [8, 9, 12], [9, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[6], [7, 13], [8, 10], [8, 9, 12], [9, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 11 true = [[7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 12 false = [[6, 7], [6, 11], [7, 13], [8, 9], [8, 10, 11], [9, 10, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [6, 11], [7, 13], [8, 9], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 12 true = [[6, 11], [7, 13], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[6, 11], [7, 13], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 13 false = [[7], [6, 11], [9, 10], [8, 9, 12], [8, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[7], [6, 11], [9, 10], [8, 9, 12], [8, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[6, 11], [7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 13 true = [[6, 11], [6, 7, 12], [8, 9, 12], [8, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 11], [6, 7, 12], [8, 9, 12], [8, 10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_4) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_17)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_22) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_23)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_122) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_124) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_64) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_128) (fg_km2_d2 hn hn1_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_129)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_122) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_124) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_96) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_128) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_129)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_119) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_120)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_122) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_122) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_123) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_122) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_122) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_123) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_123)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_124) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_124) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_128) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_129)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_131 : FcLB (evalCNF [[6, 11], [2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_130

theorem s_Prism_tri_p_132 : FcLB (evalCNF [[13], [8, 10]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_12

theorem s_Prism_tri_p_133 : FcLB (evalCNF [[12], [13], [8, 10]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_132

theorem s_Prism_tri_p_134 : FcLB (evalCNF [[8, 10], [8, 12], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_135 : FcLB (evalCNF [[7, 12], [7, 13], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_136 : FcLB (evalCNF [[7, 12], [7, 13], [8, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_137 : FcLB (evalCNF [[7, 13], [8, 10], [10, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_138 : FcLB (evalCNF [[7, 12], [8, 10], [8, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_139 : FcLB (evalCNF [[10], [12], [7, 13]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_54

theorem s_Prism_tri_p_140 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Prism_tri_p_141 : FcLB (evalCNF [[7, 12]]) 1 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_140

theorem s_Prism_tri_p_142 : FcLB (evalCNF [[13], [7, 12]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_141

theorem s_Prism_tri_p_143 : FcLB (evalCNF [[8], [13], [7, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_142

theorem s_Prism_tri_p_144 : FcLB (evalCNF [[7], [8], [10, 13]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_73

theorem s_Prism_tri_p_145 : FcLB (evalCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]]) 7 :=
  have hn : isNormCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] = true := rfl
  have hr0_7 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 7 false = [[12], [13], [8, 10]] := rfl
  have hn0_7 : isNormCNF [[12], [13], [8, 10]] = true := rfl
  have hr1_7 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 7 true = [[8, 10], [8, 12], [10, 13]] := rfl
  have hr0_8 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 8 false = [[10], [12], [7, 13]] := rfl
  have hn0_8 : isNormCNF [[10], [12], [7, 13]] = true := rfl
  have hr1_8 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 8 true = [[7, 12], [7, 13], [10, 13]] := rfl
  have hn1_8 : isNormCNF [[7, 12], [7, 13], [10, 13]] = true := rfl
  have hr0_10 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 10 false = [[8], [13], [7, 12]] := rfl
  have hn0_10 : isNormCNF [[8], [13], [7, 12]] = true := rfl
  have hr1_10 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 10 true = [[7, 12], [7, 13], [8, 12]] := rfl
  have hn1_10 : isNormCNF [[7, 12], [7, 13], [8, 12]] = true := rfl
  have hr0_12 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 12 false = [[7], [8], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[7], [8], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 12 true = [[7, 13], [8, 10], [10, 13]] := rfl
  have hn1_12 : isNormCNF [[7, 13], [8, 10], [10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 13 false = [[7], [10], [8, 12]] := rfl
  have hn0_13 : isNormCNF [[7], [10], [8, 12]] = true := rfl
  have hr1_13 : restrictCNF [[7, 12], [7, 13], [8, 10], [8, 12], [10, 13]] 13 true = [[7, 12], [8, 10], [8, 12]] := rfl
  have hn1_13 : isNormCNF [[7, 12], [8, 10], [8, 12]] = true := rfl
  cnf_first_gate (vs := [7, 8, 10, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_133 rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_133 rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_136) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_133 rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km2_d2 hn hn0_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_137) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_133 rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km2_d2 hn hn0_7 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_138) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_134)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_139 rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_136) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_139 rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_137) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_139 rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_138) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_135)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_143 rfl (le_of_ble rfl) s_Prism_tri_p_136) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_137) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_136) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_136)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_143 rfl (le_of_ble rfl) s_Prism_tri_p_136) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_138) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_136) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_136)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_144 rfl (le_of_ble rfl) s_Prism_tri_p_137) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_138) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_137) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_137)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_146 : FcLB (evalCNF [[7, 12], [7, 13], [8, 12], [10, 13], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_145

theorem s_Prism_tri_p_147 : FcLB (evalCNF [[7, 12], [7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_146

theorem s_Prism_tri_p_148 : FcLB (evalCNF [[7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_147

theorem s_Prism_tri_p_149 : FcLB (evalCNF [[6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_16

theorem s_Prism_tri_p_150 : FcLB (evalCNF [[6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_149

theorem s_Prism_tri_p_151 : FcLB (evalCNF [[6, 12], [8, 10], [8, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_152 : FcLB (evalCNF [[6, 12], [8, 9, 12], [8, 10, 11]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_151

theorem s_Prism_tri_p_153 : FcLB (evalCNF [[13], [6, 12], [8, 9, 12], [8, 10, 11]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_152

theorem s_Prism_tri_p_154 : FcLB (evalCNF [[6, 12], [9, 10], [8, 9, 12], [8, 10, 11]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_126

theorem s_Prism_tri_p_155 : FcLB (evalCNF [[2], [6, 12], [9, 10], [8, 9, 12], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_154

theorem s_Prism_tri_p_156 : FcLB (evalCNF [[2, 13], [8, 10], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_157 : FcLB (evalCNF [[2, 13], [8, 10, 11], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_156

theorem s_Prism_tri_p_158 : FcLB (evalCNF [[12], [2, 13], [8, 10, 11], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_157

theorem s_Prism_tri_p_159 : FcLB (evalCNF [[2, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_16

theorem s_Prism_tri_p_160 : FcLB (evalCNF [[8, 9], [8, 10, 11], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_14

theorem s_Prism_tri_p_161 : FcLB (evalCNF [[2, 13], [8, 9], [8, 10, 11], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_160

theorem s_Prism_tri_p_162 : FcLB (evalCNF [[6], [2, 13], [8, 9], [8, 10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_161

theorem s_Prism_tri_p_163 : FcLB (evalCNF [[2, 13], [9, 12], [9, 10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_164 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_Prism_tri_p_165 : FcLB (evalCNF [[2, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_164

theorem s_Prism_tri_p_166 : FcLB (evalCNF [[9], [2, 13]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_165

theorem s_Prism_tri_p_167 : FcLB (evalCNF [[2, 13], [9, 12]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_166

theorem s_Prism_tri_p_168 : FcLB (evalCNF [[10], [2, 13], [9, 12]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_167

theorem s_Prism_tri_p_169 : FcLB (evalCNF [[2, 13], [9, 12], [10, 11], [9, 10, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_25 s_Prism_tri_p_163 s_Prism_tri_p_31 s_Prism_tri_p_168 s_Prism_tri_p_38

theorem s_Prism_tri_p_170 : FcLB (evalCNF [[2, 13], [6, 12], [9, 12], [10, 11], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_169

theorem s_Prism_tri_p_171 : FcLB (evalCNF [[6, 12], [8, 10], [8, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_172 : FcLB (evalCNF [[13], [6, 12], [8, 10], [8, 12]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_171

theorem s_Prism_tri_p_173 : FcLB (evalCNF [[6, 12], [8, 10], [8, 12], [10, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_174 : FcLB (evalCNF [[2, 13], [6, 12], [8, 10], [8, 12], [10, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_172 s_Prism_tri_p_173

theorem s_Prism_tri_p_175 : FcLB (evalCNF [[2, 13], [6, 12], [8, 12], [10, 13], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_174

theorem s_Prism_tri_p_176 : FcLB (evalCNF [[8, 11], [9, 13], [8, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_177 : FcLB (evalCNF [[6, 12], [9, 13], [8, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_178 : FcLB (evalCNF [[9]]) 0 :=
  cnf_triv [[9]]

theorem s_Prism_tri_p_179 : FcLB (evalCNF [[9, 13]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_178

theorem s_Prism_tri_p_180 : FcLB (evalCNF [[8], [9, 13]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_179

theorem s_Prism_tri_p_181 : FcLB (evalCNF [[8, 11], [9, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_180

theorem s_Prism_tri_p_182 : FcLB (evalCNF [[12], [8, 11], [9, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_181

theorem s_Prism_tri_p_183 : FcLB (evalCNF [[6], [9, 13]]) 2 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_179

theorem s_Prism_tri_p_184 : FcLB (evalCNF [[6, 12], [9, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_183

theorem s_Prism_tri_p_185 : FcLB (evalCNF [[8], [6, 12], [9, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_184

theorem s_Prism_tri_p_186 : FcLB (evalCNF [[12], [9, 13]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_179

theorem s_Prism_tri_p_187 : FcLB (evalCNF [[8], [12], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_186

theorem s_Prism_tri_p_188 : FcLB (evalCNF [[6, 12], [8, 11], [9, 13], [8, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_176 s_Prism_tri_p_177 s_Prism_tri_p_182 s_Prism_tri_p_185 s_Prism_tri_p_187

theorem s_Prism_tri_p_189 : FcLB (evalCNF [[2, 13], [6, 12], [8, 11], [9, 13], [8, 9, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_188

theorem s_Prism_tri_p_190 : FcLB (evalCNF [[6, 12], [8, 10], [8, 9, 12], [9, 10, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_15

theorem s_Prism_tri_p_191 : FcLB (evalCNF [[2, 13], [6, 12], [8, 10], [8, 9, 12], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_190

theorem s_Prism_tri_p_192 : FcLB (evalCNF [[2, 13], [6, 12], [8, 9, 12], [9, 10, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_193 : FcLB (evalCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 10 :=
  have hn : isNormCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 2 false = [[13], [6, 12], [8, 9, 12], [8, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[13], [6, 12], [8, 9, 12], [8, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 2 true = [[6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hr0_6 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 6 false = [[12], [2, 13], [8, 10, 11], [9, 10, 13]] := rfl
  have hn0_6 : isNormCNF [[12], [2, 13], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_6 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 6 true = [[2, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 8 false = [[2, 13], [6, 12], [9, 12], [10, 11], [9, 10, 13]] := rfl
  have hn0_8 : isNormCNF [[2, 13], [6, 12], [9, 12], [10, 11], [9, 10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 8 true = [[2, 13], [6, 12], [9, 10, 13]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [6, 12], [9, 10, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 9 false = [[2, 13], [6, 12], [8, 12], [10, 13], [8, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[2, 13], [6, 12], [8, 12], [10, 13], [8, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 9 true = [[2, 13], [6, 12], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 13], [6, 12], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 10 false = [[2, 13], [6, 12], [8, 11], [9, 13], [8, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[2, 13], [6, 12], [8, 11], [9, 13], [8, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 10 true = [[2, 13], [6, 12], [8, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [6, 12], [8, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 11 false = [[2, 13], [6, 12], [8, 10], [8, 9, 12], [9, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[2, 13], [6, 12], [8, 10], [8, 9, 12], [9, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 11 true = [[2, 13], [6, 12], [8, 9, 12], [9, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [6, 12], [8, 9, 12], [9, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 12 false = [[6], [2, 13], [8, 9], [8, 10, 11], [9, 10, 13]] := rfl
  have hn0_12 : isNormCNF [[6], [2, 13], [8, 9], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 12 true = [[2, 13], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 13], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 13 false = [[2], [6, 12], [9, 10], [8, 9, 12], [8, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[2], [6, 12], [9, 10], [8, 9, 12], [8, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 13 true = [[6, 12], [8, 9, 12], [8, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 12], [8, 9, 12], [8, 10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 6, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_153) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_155) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_149) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_Prism_tri_p_149)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Prism_tri_p_159)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_158) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_159)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_155) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_170)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_155) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_175)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_155) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_189)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_192) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_192)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_191) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_192) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_192)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_155) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_162)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_194 : FcLB (evalCNF [[7], [8, 10], [9, 10], [8, 9, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_125

theorem s_Prism_tri_p_195 : FcLB (evalCNF [[7, 12], [8, 10], [9, 10], [8, 9, 12]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_125

theorem s_Prism_tri_p_196 : FcLB (evalCNF [[2, 7], [7, 12], [8, 10], [9, 10], [8, 9, 12]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_194 s_Prism_tri_p_195

theorem s_Prism_tri_p_197 : FcLB (evalCNF [[2, 7], [7, 12], [9, 10], [8, 9, 12], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_196

theorem s_Prism_tri_p_198 : FcLB (evalCNF [[2, 7], [9, 10], [6, 7, 12], [8, 9, 12], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_197

theorem s_Prism_tri_p_199 : FcLB (evalCNF [[7, 12], [2, 7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_147

theorem s_Prism_tri_p_200 : FcLB (evalCNF [[2, 7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_159

theorem s_Prism_tri_p_201 : FcLB (evalCNF [[7], [8, 9], [8, 10], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_14

theorem s_Prism_tri_p_202 : FcLB (evalCNF [[7, 13], [8, 9], [8, 10], [9, 10, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_14

theorem s_Prism_tri_p_203 : FcLB (evalCNF [[6, 7], [7, 13], [8, 9], [8, 10], [9, 10, 13]]) 8 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_201 s_Prism_tri_p_202

theorem s_Prism_tri_p_204 : FcLB (evalCNF [[6, 7], [7, 13], [8, 9], [8, 10, 11], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_203

theorem s_Prism_tri_p_205 : FcLB (evalCNF [[6, 7], [8, 9], [2, 7, 13], [8, 10, 11], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_204

theorem s_Prism_tri_p_206 : FcLB (evalCNF [[7, 12], [7, 13], [9, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_207 : FcLB (evalCNF [[10], [7, 12], [7, 13], [9, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_206

theorem s_Prism_tri_p_208 : FcLB (evalCNF [[7, 12], [7, 13], [9, 12], [10, 11], [9, 10, 13]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_207 s_Prism_tri_p_0

theorem s_Prism_tri_p_209 : FcLB (evalCNF [[7, 13], [9, 12], [10, 11], [6, 7, 12], [9, 10, 13]]) 9 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_208 s_Prism_tri_p_39

theorem s_Prism_tri_p_210 : FcLB (evalCNF [[9, 12], [10, 11], [2, 7, 13], [6, 7, 12], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_209

theorem s_Prism_tri_p_211 : FcLB (evalCNF [[7, 13], [8, 12], [10, 13], [6, 7, 12], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_146

theorem s_Prism_tri_p_212 : FcLB (evalCNF [[8, 12], [10, 13], [2, 7, 13], [6, 7, 12], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_211

theorem s_Prism_tri_p_213 : FcLB (evalCNF [[8], [7, 12], [7, 13], [9, 13]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_1

theorem s_Prism_tri_p_214 : FcLB (evalCNF [[7, 12], [7, 13], [9, 13], [8, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_215 : FcLB (evalCNF [[7, 12], [7, 13], [8, 11], [9, 13], [8, 9, 12]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_213 s_Prism_tri_p_214

theorem s_Prism_tri_p_216 : FcLB (evalCNF [[7, 12], [9, 13], [8, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Prism_tri_p_217 : FcLB (evalCNF [[7], [9, 13]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_179

theorem s_Prism_tri_p_218 : FcLB (evalCNF [[7, 12], [9, 13]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_217

theorem s_Prism_tri_p_219 : FcLB (evalCNF [[8], [7, 12], [9, 13]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_218

theorem s_Prism_tri_p_220 : FcLB (evalCNF [[7, 12], [8, 11], [9, 13], [8, 9, 12]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Prism_tri_p_176 s_Prism_tri_p_216 s_Prism_tri_p_182 s_Prism_tri_p_219 s_Prism_tri_p_187

theorem s_Prism_tri_p_221 : FcLB (evalCNF [[7, 12], [8, 11], [9, 13], [2, 7, 13], [8, 9, 12]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_215 s_Prism_tri_p_220

theorem s_Prism_tri_p_222 : FcLB (evalCNF [[8, 11], [9, 13], [2, 7, 13], [6, 7, 12], [8, 9, 12]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_221

theorem s_Prism_tri_p_223 : FcLB (evalCNF [[7, 12], [7, 13], [8, 10], [8, 9, 12], [9, 10, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_145

theorem s_Prism_tri_p_224 : FcLB (evalCNF [[7, 13], [8, 10], [6, 7, 12], [8, 9, 12], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_223

theorem s_Prism_tri_p_225 : FcLB (evalCNF [[8, 10], [2, 7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_224

theorem s_Prism_tri_p_226 : FcLB (evalCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_123

theorem s_Prism_tri_p_227 : FcLB (evalCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 12 :=
  have hn : isNormCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 2 false = [[7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hr1_2 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 2 true = [[6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_2 : isNormCNF [[6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_6 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 6 false = [[7, 12], [2, 7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn0_6 : isNormCNF [[7, 12], [2, 7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_6 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 6 true = [[2, 7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_6 : isNormCNF [[2, 7, 13], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_7 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 7 false = [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn0_7 : isNormCNF [[2, 13], [6, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_7 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 7 true = [[8, 9, 12], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_7 : isNormCNF [[8, 9, 12], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_8 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 8 false = [[9, 12], [10, 11], [2, 7, 13], [6, 7, 12], [9, 10, 13]] := rfl
  have hn0_8 : isNormCNF [[9, 12], [10, 11], [2, 7, 13], [6, 7, 12], [9, 10, 13]] = true := rfl
  have hr1_8 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 8 true = [[2, 7, 13], [6, 7, 12], [9, 10, 13]] := rfl
  have hn1_8 : isNormCNF [[2, 7, 13], [6, 7, 12], [9, 10, 13]] = true := rfl
  have hr0_9 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 9 false = [[8, 12], [10, 13], [2, 7, 13], [6, 7, 12], [8, 10, 11]] := rfl
  have hn0_9 : isNormCNF [[8, 12], [10, 13], [2, 7, 13], [6, 7, 12], [8, 10, 11]] = true := rfl
  have hr1_9 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 9 true = [[2, 7, 13], [6, 7, 12], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 7, 13], [6, 7, 12], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 10 false = [[8, 11], [9, 13], [2, 7, 13], [6, 7, 12], [8, 9, 12]] := rfl
  have hn0_10 : isNormCNF [[8, 11], [9, 13], [2, 7, 13], [6, 7, 12], [8, 9, 12]] = true := rfl
  have hr1_10 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 10 true = [[2, 7, 13], [6, 7, 12], [8, 9, 12]] := rfl
  have hn1_10 : isNormCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12]] = true := rfl
  have hr0_11 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 11 false = [[8, 10], [2, 7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]] := rfl
  have hn0_11 : isNormCNF [[8, 10], [2, 7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]] = true := rfl
  have hr1_11 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 11 true = [[2, 7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]] := rfl
  have hn1_11 : isNormCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [9, 10, 13]] = true := rfl
  have hr0_12 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 12 false = [[6, 7], [8, 9], [2, 7, 13], [8, 10, 11], [9, 10, 13]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [8, 9], [2, 7, 13], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 12 true = [[2, 7, 13], [8, 10, 11], [9, 10, 13]] := rfl
  have hn1_12 : isNormCNF [[2, 7, 13], [8, 10, 11], [9, 10, 13]] = true := rfl
  have hr0_13 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 13 false = [[2, 7], [9, 10], [6, 7, 12], [8, 9, 12], [8, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[2, 7], [9, 10], [6, 7, 12], [8, 9, 12], [8, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]] 13 true = [[6, 7, 12], [8, 9, 12], [8, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[6, 7, 12], [8, 9, 12], [8, 10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 6, 7, 8, 9, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km4 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn1_12 hr0_2 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km1_d2 hn hn1_12 hr1_2 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_Prism_tri_p_148) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_150) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_198)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km4 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_199) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_200)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km3 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km3 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_198) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_193)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_198) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_210)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_198) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_212)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km2_d1 hn hr0_11 rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_198) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_222)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_226) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Prism_tri_p_226)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_225) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_226) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_226)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_198) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Prism_tri_p_205)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Prism_tri_p_228 : FcLB (evalCNF [[0, 6, 11], [2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [9, 10, 13]]) 14 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Prism_tri_p_131 s_Prism_tri_p_227

theorem s_Prism_tri_p_229 : FcLB (evalCNF [[0, 6, 11], [2, 7, 13], [6, 7, 12], [8, 9, 12], [8, 10, 11], [5, 9, 10, 13]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_228

theorem s_Prism_tri_p_230 : FcLB (evalCNF [[0, 6, 11], [2, 7, 13], [6, 7, 12], [8, 10, 11], [4, 8, 9, 12], [5, 9, 10, 13]]) 16 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_229

theorem s_Prism_tri_p_231 : FcLB (evalCNF [[0, 6, 11], [2, 7, 13], [6, 7, 12], [3, 8, 10, 11], [4, 8, 9, 12], [5, 9, 10, 13]]) 17 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_230

theorem s_Prism_tri_p_232 : FcLB (evalCNF [[0, 6, 11], [2, 7, 13], [1, 6, 7, 12], [3, 8, 10, 11], [4, 8, 9, 12], [5, 9, 10, 13]]) 18 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Prism_tri_p_231

theorem cert_Prism_tri_p : FcLB (evalCNF [[0, 6, 11], [2, 7, 13], [1, 6, 7, 12], [3, 8, 10, 11], [4, 8, 9, 12], [5, 9, 10, 13]]) 18 :=
  s_Prism_tri_p_232

end FcKernel.Certs
