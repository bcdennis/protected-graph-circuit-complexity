import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Q3_anti_p_0 : FcLB (evalCNF [[10, 11], [11, 17], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_1 : FcLB (evalCNF [[12], [10, 11], [11, 17], [14, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_0

theorem s_Q3_anti_p_2 : FcLB (evalCNF [[10, 11], [11, 17], [14, 17], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_3 : FcLB (evalCNF [[10, 11], [11, 17], [12, 13], [14, 17], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_1 s_Q3_anti_p_2

theorem s_Q3_anti_p_4 : FcLB (evalCNF [[12, 13], [14, 17], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_5 : FcLB (evalCNF [[10, 11], [14, 17], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_6 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Q3_anti_p_7 : FcLB (evalCNF [[14, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_6

theorem s_Q3_anti_p_8 : FcLB (evalCNF [[12], [14, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_7

theorem s_Q3_anti_p_9 : FcLB (evalCNF [[12, 13], [14, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_8

theorem s_Q3_anti_p_10 : FcLB (evalCNF [[10], [12, 13], [14, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_9

theorem s_Q3_anti_p_11 : FcLB (evalCNF [[10], [14, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_7

theorem s_Q3_anti_p_12 : FcLB (evalCNF [[10, 11], [14, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_11

theorem s_Q3_anti_p_13 : FcLB (evalCNF [[12], [10, 11], [14, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_12

theorem s_Q3_anti_p_14 : FcLB (evalCNF [[10], [12], [14, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_8

theorem s_Q3_anti_p_15 : FcLB (evalCNF [[10, 11], [12, 13], [14, 17], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_4 s_Q3_anti_p_5 s_Q3_anti_p_10 s_Q3_anti_p_13 s_Q3_anti_p_14

theorem s_Q3_anti_p_16 : FcLB (evalCNF [[10, 11], [12, 13], [14, 17], [10, 12, 14], [11, 15, 17]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_3 s_Q3_anti_p_15

theorem s_Q3_anti_p_17 : FcLB (evalCNF [[10, 11], [12, 13], [13, 16], [14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_16

theorem s_Q3_anti_p_18 : FcLB (evalCNF [[9], [10, 11], [12, 13], [13, 16], [14, 17], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_17

theorem s_Q3_anti_p_19 : FcLB (evalCNF [[10, 11], [10, 14], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_20 : FcLB (evalCNF [[15], [10, 11], [10, 14], [14, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_19

theorem s_Q3_anti_p_21 : FcLB (evalCNF [[10, 11], [10, 14], [14, 17], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_22 : FcLB (evalCNF [[10, 11], [10, 14], [14, 17], [15, 16], [11, 15, 17]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_20 s_Q3_anti_p_21

theorem s_Q3_anti_p_23 : FcLB (evalCNF [[14, 17], [15, 16], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_24 : FcLB (evalCNF [[10, 11], [15, 16], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_25 : FcLB (evalCNF [[15], [14, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_7

theorem s_Q3_anti_p_26 : FcLB (evalCNF [[14, 17], [15, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_25

theorem s_Q3_anti_p_27 : FcLB (evalCNF [[11], [14, 17], [15, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_26

theorem s_Q3_anti_p_28 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Q3_anti_p_29 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_28

theorem s_Q3_anti_p_30 : FcLB (evalCNF [[10], [15, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_29

theorem s_Q3_anti_p_31 : FcLB (evalCNF [[10, 11], [15, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_30

theorem s_Q3_anti_p_32 : FcLB (evalCNF [[17], [10, 11], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_31

theorem s_Q3_anti_p_33 : FcLB (evalCNF [[17], [15, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_29

theorem s_Q3_anti_p_34 : FcLB (evalCNF [[11], [17], [15, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_33

theorem s_Q3_anti_p_35 : FcLB (evalCNF [[10, 11], [14, 17], [15, 16], [11, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_23 s_Q3_anti_p_24 s_Q3_anti_p_27 s_Q3_anti_p_32 s_Q3_anti_p_34

theorem s_Q3_anti_p_36 : FcLB (evalCNF [[10, 11], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_22 s_Q3_anti_p_35

theorem s_Q3_anti_p_37 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_36

theorem s_Q3_anti_p_38 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_37

theorem s_Q3_anti_p_39 : FcLB (evalCNF [[8], [10, 11], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_37

theorem s_Q3_anti_p_40 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_17

theorem s_Q3_anti_p_41 : FcLB (evalCNF [[8, 9], [9, 16], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_42 : FcLB (evalCNF [[12], [8, 9], [9, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_41

theorem s_Q3_anti_p_43 : FcLB (evalCNF [[8, 9], [9, 16], [13, 16], [8, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_44 : FcLB (evalCNF [[8, 9], [9, 16], [12, 14], [13, 16], [8, 12, 13]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_42 s_Q3_anti_p_43

theorem s_Q3_anti_p_45 : FcLB (evalCNF [[12, 14], [13, 16], [8, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_46 : FcLB (evalCNF [[8, 9], [13, 16], [8, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_47 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Q3_anti_p_48 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_47

theorem s_Q3_anti_p_49 : FcLB (evalCNF [[12], [13, 16]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_48

theorem s_Q3_anti_p_50 : FcLB (evalCNF [[12, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_49

theorem s_Q3_anti_p_51 : FcLB (evalCNF [[8], [12, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_50

theorem s_Q3_anti_p_52 : FcLB (evalCNF [[8], [13, 16]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_48

theorem s_Q3_anti_p_53 : FcLB (evalCNF [[8, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_52

theorem s_Q3_anti_p_54 : FcLB (evalCNF [[12], [8, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_53

theorem s_Q3_anti_p_55 : FcLB (evalCNF [[8], [12], [13, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_49

theorem s_Q3_anti_p_56 : FcLB (evalCNF [[8, 9], [12, 14], [13, 16], [8, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_45 s_Q3_anti_p_46 s_Q3_anti_p_51 s_Q3_anti_p_54 s_Q3_anti_p_55

theorem s_Q3_anti_p_57 : FcLB (evalCNF [[8, 9], [12, 14], [13, 16], [8, 12, 13], [9, 15, 16]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_44 s_Q3_anti_p_56

theorem s_Q3_anti_p_58 : FcLB (evalCNF [[8, 9], [12, 14], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_57

theorem s_Q3_anti_p_59 : FcLB (evalCNF [[11], [8, 9], [12, 14], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_58

theorem s_Q3_anti_p_60 : FcLB (evalCNF [[8, 9], [8, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_61 : FcLB (evalCNF [[15], [8, 9], [8, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_60

theorem s_Q3_anti_p_62 : FcLB (evalCNF [[8, 9], [8, 13], [13, 16], [9, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_63 : FcLB (evalCNF [[8, 9], [8, 13], [13, 16], [15, 17], [9, 15, 16]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_61 s_Q3_anti_p_62

theorem s_Q3_anti_p_64 : FcLB (evalCNF [[13, 16], [15, 17], [9, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_65 : FcLB (evalCNF [[8, 9], [15, 17], [9, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_66 : FcLB (evalCNF [[15]]) 0 :=
  cnf_triv [[15]]

theorem s_Q3_anti_p_67 : FcLB (evalCNF [[15, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_66

theorem s_Q3_anti_p_68 : FcLB (evalCNF [[13], [15, 17]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_67

theorem s_Q3_anti_p_69 : FcLB (evalCNF [[13, 16], [15, 17]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_68

theorem s_Q3_anti_p_70 : FcLB (evalCNF [[9], [13, 16], [15, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_69

theorem s_Q3_anti_p_71 : FcLB (evalCNF [[8], [15, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_67

theorem s_Q3_anti_p_72 : FcLB (evalCNF [[8, 9], [15, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_71

theorem s_Q3_anti_p_73 : FcLB (evalCNF [[16], [8, 9], [15, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_72

theorem s_Q3_anti_p_74 : FcLB (evalCNF [[16], [15, 17]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_67

theorem s_Q3_anti_p_75 : FcLB (evalCNF [[9], [16], [15, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_74

theorem s_Q3_anti_p_76 : FcLB (evalCNF [[8, 9], [13, 16], [15, 17], [9, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_64 s_Q3_anti_p_65 s_Q3_anti_p_70 s_Q3_anti_p_73 s_Q3_anti_p_75

theorem s_Q3_anti_p_77 : FcLB (evalCNF [[8, 9], [13, 16], [15, 17], [8, 12, 13], [9, 15, 16]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_63 s_Q3_anti_p_76

theorem s_Q3_anti_p_78 : FcLB (evalCNF [[8, 9], [13, 16], [14, 17], [15, 17], [8, 12, 13], [9, 15, 16]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_77

theorem s_Q3_anti_p_79 : FcLB (evalCNF [[8, 9], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_78

theorem s_Q3_anti_p_80 : FcLB (evalCNF [[10], [8, 9], [13, 16], [14, 17], [15, 17], [8, 12, 13], [9, 15, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_78

theorem s_Q3_anti_p_81 : FcLB (evalCNF [[8, 9], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_58

theorem s_Q3_anti_p_82 : FcLB (evalCNF [[10, 11], [10, 14], [13, 16], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_22

theorem s_Q3_anti_p_83 : FcLB (evalCNF [[8], [10, 11], [10, 14], [13, 16], [14, 17], [15, 16], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_82

theorem s_Q3_anti_p_84 : FcLB (evalCNF [[9, 15], [10, 11], [10, 14], [14, 17], [11, 15, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_20 s_Q3_anti_p_21

theorem s_Q3_anti_p_85 : FcLB (evalCNF [[8, 9], [9, 15], [10, 11], [10, 14], [14, 17], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_84

theorem s_Q3_anti_p_86 : FcLB (evalCNF [[13], [8, 9], [9, 15], [10, 11], [10, 14], [14, 17], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_85

theorem s_Q3_anti_p_87 : FcLB (evalCNF [[8, 13], [10, 11], [10, 14], [13, 16], [14, 17], [11, 15, 17]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_88 : FcLB (evalCNF [[8, 9], [8, 13], [10, 11], [10, 14], [14, 17], [11, 15, 17]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_89 : FcLB (evalCNF [[8], [10, 11], [10, 14], [14, 17], [11, 15, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_21

theorem s_Q3_anti_p_90 : FcLB (evalCNF [[8, 13], [10, 11], [10, 14], [14, 17], [11, 15, 17]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_89

theorem s_Q3_anti_p_91 : FcLB (evalCNF [[8, 9], [8, 13], [10, 11], [10, 14], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 16) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_83 s_Q3_anti_p_86 s_Q3_anti_p_87 s_Q3_anti_p_88 s_Q3_anti_p_90

theorem s_Q3_anti_p_92 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_35

theorem s_Q3_anti_p_93 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_92

theorem s_Q3_anti_p_94 : FcLB (evalCNF [[10, 11], [14, 17], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_95 : FcLB (evalCNF [[9, 15], [14, 17], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_96 : FcLB (evalCNF [[15], [10, 11], [14, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_12

theorem s_Q3_anti_p_97 : FcLB (evalCNF [[9], [14, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_7

theorem s_Q3_anti_p_98 : FcLB (evalCNF [[9, 15], [14, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_97

theorem s_Q3_anti_p_99 : FcLB (evalCNF [[11], [9, 15], [14, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_98

theorem s_Q3_anti_p_100 : FcLB (evalCNF [[11], [15], [14, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_25

theorem s_Q3_anti_p_101 : FcLB (evalCNF [[9, 15], [10, 11], [14, 17], [11, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_94 s_Q3_anti_p_95 s_Q3_anti_p_96 s_Q3_anti_p_99 s_Q3_anti_p_100

theorem s_Q3_anti_p_102 : FcLB (evalCNF [[10, 11], [14, 17], [9, 15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_101

theorem s_Q3_anti_p_103 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [9, 15, 16], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_102

theorem s_Q3_anti_p_104 : FcLB (evalCNF [[13], [10, 11], [14, 17], [11, 15, 17]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_94

theorem s_Q3_anti_p_105 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [11, 15, 17]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_104

theorem s_Q3_anti_p_106 : FcLB (evalCNF [[9], [10, 11], [13, 16], [14, 17], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_105

theorem s_Q3_anti_p_107 : FcLB (evalCNF [[8], [10, 11], [14, 17], [11, 15, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_94

theorem s_Q3_anti_p_108 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [11, 15, 17]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_107

theorem s_Q3_anti_p_109 : FcLB (evalCNF [[16], [8, 9], [10, 11], [14, 17], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_108

theorem s_Q3_anti_p_110 : FcLB (evalCNF [[16], [10, 11], [14, 17], [11, 15, 17]]) 6 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_94

theorem s_Q3_anti_p_111 : FcLB (evalCNF [[9], [16], [10, 11], [14, 17], [11, 15, 17]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_110

theorem s_Q3_anti_p_112 : FcLB (evalCNF [[8, 9], [10, 11], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_93 s_Q3_anti_p_103 s_Q3_anti_p_106 s_Q3_anti_p_109 s_Q3_anti_p_111

theorem s_Q3_anti_p_113 : FcLB (evalCNF [[8, 12], [10, 11], [11, 17], [14, 17], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_1 s_Q3_anti_p_2

theorem s_Q3_anti_p_114 : FcLB (evalCNF [[8, 12], [14, 17], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_115 : FcLB (evalCNF [[8], [14, 17]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_7

theorem s_Q3_anti_p_116 : FcLB (evalCNF [[8, 12], [14, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_115

theorem s_Q3_anti_p_117 : FcLB (evalCNF [[10], [8, 12], [14, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_116

theorem s_Q3_anti_p_118 : FcLB (evalCNF [[8, 12], [10, 11], [14, 17], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_5 s_Q3_anti_p_114 s_Q3_anti_p_13 s_Q3_anti_p_117 s_Q3_anti_p_14

theorem s_Q3_anti_p_119 : FcLB (evalCNF [[8, 12], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_113 s_Q3_anti_p_118

theorem s_Q3_anti_p_120 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_119

theorem s_Q3_anti_p_121 : FcLB (evalCNF [[16], [8, 9], [8, 12], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_120

theorem s_Q3_anti_p_122 : FcLB (evalCNF [[9, 15], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_84 s_Q3_anti_p_101

theorem s_Q3_anti_p_123 : FcLB (evalCNF [[10, 11], [14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_122

theorem s_Q3_anti_p_124 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_123

theorem s_Q3_anti_p_125 : FcLB (evalCNF [[8, 9], [9, 16], [10, 12], [13, 16], [8, 12, 13]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_42 s_Q3_anti_p_43

theorem s_Q3_anti_p_126 : FcLB (evalCNF [[10, 12], [13, 16], [8, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_127 : FcLB (evalCNF [[10], [13, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_48

theorem s_Q3_anti_p_128 : FcLB (evalCNF [[10, 12], [13, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_127

theorem s_Q3_anti_p_129 : FcLB (evalCNF [[8], [10, 12], [13, 16]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_128

theorem s_Q3_anti_p_130 : FcLB (evalCNF [[8, 9], [10, 12], [13, 16], [8, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_126 s_Q3_anti_p_46 s_Q3_anti_p_129 s_Q3_anti_p_54 s_Q3_anti_p_55

theorem s_Q3_anti_p_131 : FcLB (evalCNF [[8, 9], [10, 12], [13, 16], [8, 12, 13], [9, 15, 16]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_125 s_Q3_anti_p_130

theorem s_Q3_anti_p_132 : FcLB (evalCNF [[8, 9], [10, 11], [10, 12], [13, 16], [8, 12, 13], [9, 15, 16]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_131

theorem s_Q3_anti_p_133 : FcLB (evalCNF [[17], [8, 9], [10, 11], [10, 12], [13, 16], [8, 12, 13], [9, 15, 16]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_132

theorem s_Q3_anti_p_134 : FcLB (evalCNF [[8, 9], [8, 13], [11, 15], [13, 16], [9, 15, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_61 s_Q3_anti_p_62

theorem s_Q3_anti_p_135 : FcLB (evalCNF [[11, 15], [13, 16], [9, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_136 : FcLB (evalCNF [[8, 9], [13, 16], [9, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_137 : FcLB (evalCNF [[11], [13, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_48

theorem s_Q3_anti_p_138 : FcLB (evalCNF [[11, 15], [13, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_137

theorem s_Q3_anti_p_139 : FcLB (evalCNF [[9], [11, 15], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_138

theorem s_Q3_anti_p_140 : FcLB (evalCNF [[15], [8, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_53

theorem s_Q3_anti_p_141 : FcLB (evalCNF [[15], [13, 16]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_48

theorem s_Q3_anti_p_142 : FcLB (evalCNF [[9], [15], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_141

theorem s_Q3_anti_p_143 : FcLB (evalCNF [[8, 9], [11, 15], [13, 16], [9, 15, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_135 s_Q3_anti_p_136 s_Q3_anti_p_139 s_Q3_anti_p_140 s_Q3_anti_p_142

theorem s_Q3_anti_p_144 : FcLB (evalCNF [[8, 9], [11, 15], [13, 16], [8, 12, 13], [9, 15, 16]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_134 s_Q3_anti_p_143

theorem s_Q3_anti_p_145 : FcLB (evalCNF [[8, 9], [13, 16], [8, 12, 13], [9, 15, 16], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_144

theorem s_Q3_anti_p_146 : FcLB (evalCNF [[8, 9], [10, 11], [13, 16], [8, 12, 13], [9, 15, 16], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_145

theorem s_Q3_anti_p_147 : FcLB (evalCNF [[10, 11], [11, 17], [12, 13], [13, 16], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_3

theorem s_Q3_anti_p_148 : FcLB (evalCNF [[9], [10, 11], [11, 17], [12, 13], [13, 16], [14, 17], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_147

theorem s_Q3_anti_p_149 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [11, 17], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_113

theorem s_Q3_anti_p_150 : FcLB (evalCNF [[16], [8, 9], [8, 12], [10, 11], [11, 17], [14, 17], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_149

theorem s_Q3_anti_p_151 : FcLB (evalCNF [[9, 16], [10, 11], [11, 17], [13, 16], [14, 17], [10, 12, 14]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_152 : FcLB (evalCNF [[8, 9], [9, 16], [10, 11], [11, 17], [14, 17], [10, 12, 14]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_153 : FcLB (evalCNF [[9], [10, 11], [11, 17], [14, 17], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_2

theorem s_Q3_anti_p_154 : FcLB (evalCNF [[9, 16], [10, 11], [11, 17], [14, 17], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_153

theorem s_Q3_anti_p_155 : FcLB (evalCNF [[8, 9], [9, 16], [10, 11], [11, 17], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]]) 11 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_148 s_Q3_anti_p_150 s_Q3_anti_p_151 s_Q3_anti_p_152 s_Q3_anti_p_154

theorem s_Q3_anti_p_156 : FcLB (evalCNF [[10, 11], [12, 13], [13, 16], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_15

theorem s_Q3_anti_p_157 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_156

theorem s_Q3_anti_p_158 : FcLB (evalCNF [[9], [10, 11], [12, 13], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_15

theorem s_Q3_anti_p_159 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [8, 12, 13], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_158

theorem s_Q3_anti_p_160 : FcLB (evalCNF [[13], [10, 11], [14, 17], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_5

theorem s_Q3_anti_p_161 : FcLB (evalCNF [[10, 11], [13, 16], [14, 17], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_160

theorem s_Q3_anti_p_162 : FcLB (evalCNF [[8], [10, 11], [13, 16], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_161

theorem s_Q3_anti_p_163 : FcLB (evalCNF [[8], [10, 11], [14, 17], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_5

theorem s_Q3_anti_p_164 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_163

theorem s_Q3_anti_p_165 : FcLB (evalCNF [[13], [8, 9], [10, 11], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_164

theorem s_Q3_anti_p_166 : FcLB (evalCNF [[8], [13], [10, 11], [14, 17], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_160

theorem s_Q3_anti_p_167 : FcLB (evalCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]]) 11 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_157 s_Q3_anti_p_159 s_Q3_anti_p_162 s_Q3_anti_p_165 s_Q3_anti_p_166

theorem s_Q3_anti_p_168 : FcLB (evalCNF [[8, 9], [9, 15], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_122

theorem s_Q3_anti_p_169 : FcLB (evalCNF [[13], [8, 9], [9, 15], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_168

theorem s_Q3_anti_p_170 : FcLB (evalCNF [[9], [10, 11], [12, 13], [14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_16

theorem s_Q3_anti_p_171 : FcLB (evalCNF [[8, 9], [10, 11], [14, 17], [8, 12, 13], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_170

theorem s_Q3_anti_p_172 : FcLB (evalCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 14 :=
  have hn : isNormCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 8 false = [[9], [10, 11], [12, 13], [13, 16], [14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hr1_8 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 8 true = [[10, 11], [13, 16], [14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 9 false = [[8], [10, 11], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 11], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 9 true = [[10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 10 false = [[11], [8, 9], [12, 14], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16]] := rfl
  have hn0_10 : isNormCNF [[11], [8, 9], [12, 14], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 10 true = [[8, 9], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [11, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [11, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 11 false = [[10], [8, 9], [13, 16], [14, 17], [15, 17], [8, 12, 13], [9, 15, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [8, 9], [13, 16], [14, 17], [15, 17], [8, 12, 13], [9, 15, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 11 true = [[8, 9], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 12 false = [[8, 9], [8, 13], [10, 11], [10, 14], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]] := rfl
  have hn0_12 : isNormCNF [[8, 9], [8, 13], [10, 11], [10, 14], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 12 true = [[8, 9], [10, 11], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [10, 11], [13, 16], [14, 17], [9, 15, 16], [11, 15, 17]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 13 false = [[16], [8, 9], [8, 12], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[16], [8, 9], [8, 12], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 13 true = [[8, 9], [10, 11], [14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [10, 11], [14, 17], [9, 15, 16], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 14 false = [[17], [8, 9], [10, 11], [10, 12], [13, 16], [8, 12, 13], [9, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[17], [8, 9], [10, 11], [10, 12], [13, 16], [8, 12, 13], [9, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 14 true = [[8, 9], [10, 11], [13, 16], [8, 12, 13], [9, 15, 16], [11, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [10, 11], [13, 16], [8, 12, 13], [9, 15, 16], [11, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 15 false = [[8, 9], [9, 16], [10, 11], [11, 17], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]] := rfl
  have hn0_15 : isNormCNF [[8, 9], [9, 16], [10, 11], [11, 17], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 15 true = [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 16 false = [[13], [8, 9], [9, 15], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[13], [8, 9], [9, 15], [10, 11], [14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 16 true = [[8, 9], [10, 11], [14, 17], [8, 12, 13], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [10, 11], [14, 17], [8, 12, 13], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 17 false = [[14], [8, 9], [10, 11], [11, 15], [13, 16], [8, 12, 13], [9, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[14], [8, 9], [10, 11], [11, 15], [13, 16], [8, 12, 13], [9, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [10, 11], [13, 16], [14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]] 17 true = [[8, 9], [10, 11], [13, 16], [8, 12, 13], [9, 15, 16], [10, 12, 14]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [10, 11], [13, 16], [8, 12, 13], [9, 15, 16], [10, 12, 14]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_18) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_38)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_39) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_40)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_59) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_79)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_80) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_81)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_91) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_121) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_124)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_133) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_133) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_146) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_133) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_133) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_146) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_133) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_133) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_146) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_146)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_155) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_155) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_167) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_155) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_155) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_167) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_167)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_169) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_169) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_171) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_171)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_anti_p_173 : FcLB (evalCNF [[8, 9], [10, 11], [13, 16], [7, 14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 15 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_172

theorem s_Q3_anti_p_174 : FcLB (evalCNF [[8, 9], [10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_173

theorem s_Q3_anti_p_175 : FcLB (evalCNF [[8, 9], [1, 10, 11], [6, 13, 16], [7, 14, 17], [8, 12, 13], [9, 15, 16], [10, 12, 14], [11, 15, 17]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_174

theorem s_Q3_anti_p_176 : FcLB (evalCNF [[12, 13], [12, 14], [14, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_177 : FcLB (evalCNF [[16], [12, 13], [12, 14], [14, 17]]) 5 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_176

theorem s_Q3_anti_p_178 : FcLB (evalCNF [[12, 13], [12, 14], [13, 16], [14, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_179 : FcLB (evalCNF [[12, 13], [12, 14], [13, 16], [14, 17], [15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_177 s_Q3_anti_p_178

theorem s_Q3_anti_p_180 : FcLB (evalCNF [[11], [12, 13], [12, 14], [13, 16], [14, 17], [15, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_179

theorem s_Q3_anti_p_181 : FcLB (evalCNF [[14, 17], [15, 16], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_182 : FcLB (evalCNF [[13], [14, 17], [15, 16], [15, 17]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_181

theorem s_Q3_anti_p_183 : FcLB (evalCNF [[13, 16], [14, 17], [15, 16], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_184 : FcLB (evalCNF [[12, 13], [13, 16], [14, 17], [15, 16], [15, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_182 s_Q3_anti_p_183

theorem s_Q3_anti_p_185 : FcLB (evalCNF [[12, 13], [13, 16], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_184

theorem s_Q3_anti_p_186 : FcLB (evalCNF [[10], [12, 13], [13, 16], [14, 17], [15, 16], [15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_184

theorem s_Q3_anti_p_187 : FcLB (evalCNF [[12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_179

theorem s_Q3_anti_p_188 : FcLB (evalCNF [[13], [10, 11], [10, 14], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_22

theorem s_Q3_anti_p_189 : FcLB (evalCNF [[12, 13], [13, 16], [15, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_190 : FcLB (evalCNF [[10], [12, 13], [13, 16], [15, 16]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_189

theorem s_Q3_anti_p_191 : FcLB (evalCNF [[10, 12], [12, 13], [13, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_192 : FcLB (evalCNF [[10, 11], [10, 12], [12, 13], [13, 16], [15, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_190 s_Q3_anti_p_191

theorem s_Q3_anti_p_193 : FcLB (evalCNF [[17], [10, 11], [10, 12], [12, 13], [13, 16], [15, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_192

theorem s_Q3_anti_p_194 : FcLB (evalCNF [[11], [12, 13], [13, 16], [15, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_189

theorem s_Q3_anti_p_195 : FcLB (evalCNF [[11, 15], [12, 13], [13, 16], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_196 : FcLB (evalCNF [[10, 11], [11, 15], [12, 13], [13, 16], [15, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_194 s_Q3_anti_p_195

theorem s_Q3_anti_p_197 : FcLB (evalCNF [[10, 11], [12, 13], [13, 16], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_196

theorem s_Q3_anti_p_198 : FcLB (evalCNF [[16], [10, 11], [11, 17], [12, 13], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_3

theorem s_Q3_anti_p_199 : FcLB (evalCNF [[14], [10, 11], [11, 15], [12, 13], [13, 16], [15, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_196

theorem s_Q3_anti_p_200 : FcLB (evalCNF [[10, 11], [12, 13], [13, 16], [15, 16], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_192

theorem s_Q3_anti_p_201 : FcLB (evalCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]]) 11 :=
  have hn : isNormCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 10 false = [[11], [12, 13], [12, 14], [13, 16], [14, 17], [15, 16]] := rfl
  have hr1_10 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 10 true = [[12, 13], [13, 16], [14, 17], [15, 16], [11, 15, 17]] := rfl
  have hr0_11 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 11 false = [[10], [12, 13], [13, 16], [14, 17], [15, 16], [15, 17]] := rfl
  have hn0_11 : isNormCNF [[10], [12, 13], [13, 16], [14, 17], [15, 16], [15, 17]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 11 true = [[12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 12 false = [[13], [10, 11], [10, 14], [14, 17], [15, 16], [11, 15, 17]] := rfl
  have hn0_12 : isNormCNF [[13], [10, 11], [10, 14], [14, 17], [15, 16], [11, 15, 17]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 12 true = [[10, 11], [13, 16], [14, 17], [15, 16], [11, 15, 17]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [13, 16], [14, 17], [15, 16], [11, 15, 17]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 13 false = [[12], [16], [10, 11], [14, 17], [11, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[12], [16], [10, 11], [14, 17], [11, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 13 true = [[10, 11], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 14 false = [[17], [10, 11], [10, 12], [12, 13], [13, 16], [15, 16]] := rfl
  have hn0_14 : isNormCNF [[17], [10, 11], [10, 12], [12, 13], [13, 16], [15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 14 true = [[10, 11], [12, 13], [13, 16], [15, 16], [11, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [12, 13], [13, 16], [15, 16], [11, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 15 false = [[16], [10, 11], [11, 17], [12, 13], [14, 17], [10, 12, 14]] := rfl
  have hn0_15 : isNormCNF [[16], [10, 11], [11, 17], [12, 13], [14, 17], [10, 12, 14]] = true := rfl
  have hr1_15 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 15 true = [[10, 11], [12, 13], [13, 16], [14, 17], [10, 12, 14]] := rfl
  have hn1_15 : isNormCNF [[10, 11], [12, 13], [13, 16], [14, 17], [10, 12, 14]] = true := rfl
  have hr0_16 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 16 false = [[13], [15], [10, 11], [14, 17], [10, 12, 14]] := rfl
  have hn0_16 : isNormCNF [[13], [15], [10, 11], [14, 17], [10, 12, 14]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 16 true = [[10, 11], [12, 13], [14, 17], [10, 12, 14], [11, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [12, 13], [14, 17], [10, 12, 14], [11, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 17 false = [[14], [10, 11], [11, 15], [12, 13], [13, 16], [15, 16]] := rfl
  have hn0_17 : isNormCNF [[14], [10, 11], [11, 15], [12, 13], [13, 16], [15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [12, 13], [13, 16], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]] 17 true = [[10, 11], [12, 13], [13, 16], [15, 16], [10, 12, 14]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [12, 13], [13, 16], [15, 16], [10, 12, 14]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_180) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_185)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_186) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_187)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_188) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_92)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_198) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_156) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_16) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_199) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_200) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_36)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_193) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_197)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_198) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_198) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_156) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_anti_p_156)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_198) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_198) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_156) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_156)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_199) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_200) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_16) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_anti_p_16)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_anti_p_202 : FcLB (evalCNF [[10, 11], [12, 13], [13, 16], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 12 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_201

theorem s_Q3_anti_p_203 : FcLB (evalCNF [[12, 13], [13, 16], [15, 16], [1, 10, 11], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_202

theorem s_Q3_anti_p_204 : FcLB (evalCNF [[10, 11], [12, 13], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_36

theorem s_Q3_anti_p_205 : FcLB (evalCNF [[10, 11], [12, 13], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_204

theorem s_Q3_anti_p_206 : FcLB (evalCNF [[12], [14, 17], [15, 16], [15, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_181

theorem s_Q3_anti_p_207 : FcLB (evalCNF [[12, 14], [14, 17], [15, 16], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_208 : FcLB (evalCNF [[12, 13], [12, 14], [14, 17], [15, 16], [15, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_206 s_Q3_anti_p_207

theorem s_Q3_anti_p_209 : FcLB (evalCNF [[12, 13], [12, 14], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_208

theorem s_Q3_anti_p_210 : FcLB (evalCNF [[12, 13], [14, 17], [15, 16], [10, 12, 14], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_209

theorem s_Q3_anti_p_211 : FcLB (evalCNF [[12, 13], [15, 16], [7, 14, 17], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_210

theorem s_Q3_anti_p_212 : FcLB (evalCNF [[1, 11], [15, 16], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_213 : FcLB (evalCNF [[1], [15, 16]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_29

theorem s_Q3_anti_p_214 : FcLB (evalCNF [[1, 11], [15, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_213

theorem s_Q3_anti_p_215 : FcLB (evalCNF [[17], [1, 11], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_214

theorem s_Q3_anti_p_216 : FcLB (evalCNF [[1, 11], [14, 17], [15, 16], [11, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_23 s_Q3_anti_p_212 s_Q3_anti_p_27 s_Q3_anti_p_215 s_Q3_anti_p_34

theorem s_Q3_anti_p_217 : FcLB (evalCNF [[12], [1, 11], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_216

theorem s_Q3_anti_p_218 : FcLB (evalCNF [[1, 11], [12, 14], [14, 17], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_216

theorem s_Q3_anti_p_219 : FcLB (evalCNF [[1, 11], [12, 13], [12, 14], [14, 17], [15, 16], [11, 15, 17]]) 10 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_217 s_Q3_anti_p_218

theorem s_Q3_anti_p_220 : FcLB (evalCNF [[1, 11], [12, 13], [12, 14], [15, 16], [7, 14, 17], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_219

theorem s_Q3_anti_p_221 : FcLB (evalCNF [[1, 10], [14, 17], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_222 : FcLB (evalCNF [[1], [14, 17]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_7

theorem s_Q3_anti_p_223 : FcLB (evalCNF [[1, 10], [14, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_222

theorem s_Q3_anti_p_224 : FcLB (evalCNF [[12], [1, 10], [14, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_223

theorem s_Q3_anti_p_225 : FcLB (evalCNF [[1, 10], [12, 13], [14, 17], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_4 s_Q3_anti_p_221 s_Q3_anti_p_10 s_Q3_anti_p_224 s_Q3_anti_p_14

theorem s_Q3_anti_p_226 : FcLB (evalCNF [[15], [1, 10], [12, 13], [14, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_225

theorem s_Q3_anti_p_227 : FcLB (evalCNF [[1, 10], [12, 13], [14, 17], [15, 17], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_225

theorem s_Q3_anti_p_228 : FcLB (evalCNF [[1, 10], [12, 13], [14, 17], [15, 16], [15, 17], [10, 12, 14]]) 10 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_226 s_Q3_anti_p_227

theorem s_Q3_anti_p_229 : FcLB (evalCNF [[1, 10], [12, 13], [15, 16], [15, 17], [7, 14, 17], [10, 12, 14]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_228

theorem s_Q3_anti_p_230 : FcLB (evalCNF [[12, 13], [14, 17], [15, 16], [1, 10, 11], [10, 12, 14], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_204

theorem s_Q3_anti_p_231 : FcLB (evalCNF [[10, 11], [11, 15], [15, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_232 : FcLB (evalCNF [[12], [10, 11], [11, 15], [15, 16]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_231

theorem s_Q3_anti_p_233 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_234 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 13], [15, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_232 s_Q3_anti_p_233

theorem s_Q3_anti_p_235 : FcLB (evalCNF [[10, 11], [10, 12], [12, 13], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_234

theorem s_Q3_anti_p_236 : FcLB (evalCNF [[10, 11], [12, 13], [15, 16], [10, 12, 14], [11, 15, 17]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_235

theorem s_Q3_anti_p_237 : FcLB (evalCNF [[12, 13], [15, 16], [1, 10, 11], [10, 12, 14], [11, 15, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_236

theorem s_Q3_anti_p_238 : FcLB (evalCNF [[7, 17], [15, 16], [11, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_anti_p_239 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_Q3_anti_p_240 : FcLB (evalCNF [[7, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_239

theorem s_Q3_anti_p_241 : FcLB (evalCNF [[15], [7, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_240

theorem s_Q3_anti_p_242 : FcLB (evalCNF [[7, 17], [15, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_241

theorem s_Q3_anti_p_243 : FcLB (evalCNF [[11], [7, 17], [15, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_242

theorem s_Q3_anti_p_244 : FcLB (evalCNF [[7, 17], [10, 11], [15, 16], [11, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_anti_p_24 s_Q3_anti_p_238 s_Q3_anti_p_32 s_Q3_anti_p_243 s_Q3_anti_p_34

theorem s_Q3_anti_p_245 : FcLB (evalCNF [[12], [7, 17], [10, 11], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_244

theorem s_Q3_anti_p_246 : FcLB (evalCNF [[7, 17], [10, 11], [10, 12], [15, 16], [11, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_244

theorem s_Q3_anti_p_247 : FcLB (evalCNF [[7, 17], [10, 11], [10, 12], [12, 13], [15, 16], [11, 15, 17]]) 10 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_anti_p_245 s_Q3_anti_p_246

theorem s_Q3_anti_p_248 : FcLB (evalCNF [[7, 17], [10, 12], [12, 13], [15, 16], [1, 10, 11], [11, 15, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_anti_p_247

theorem s_Q3_anti_p_249 : FcLB (evalCNF [[10, 11], [12, 13], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
