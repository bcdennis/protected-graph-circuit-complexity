import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_Q3_adj_p_0 : FcLB (evalCNF [[11, 12], [11, 13], [12, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_1 : FcLB (evalCNF [[11, 12], [11, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_2 : FcLB (evalCNF [[11, 12], [11, 13], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1

theorem s_Q3_adj_p_3 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15, 17], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_0 s_Q3_adj_p_2

theorem s_Q3_adj_p_4 : FcLB (evalCNF [[11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_3

theorem s_Q3_adj_p_5 : FcLB (evalCNF [[10], [11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_4

theorem s_Q3_adj_p_6 : FcLB (evalCNF [[14, 15], [14, 16], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_7 : FcLB (evalCNF [[12], [14, 15], [14, 16], [16, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_6

theorem s_Q3_adj_p_8 : FcLB (evalCNF [[14, 15], [14, 16], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_9 : FcLB (evalCNF [[11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_7 s_Q3_adj_p_8

theorem s_Q3_adj_p_10 : FcLB (evalCNF [[14, 15], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_11 : FcLB (evalCNF [[11, 12], [16, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_12 : FcLB (evalCNF [[16]]) 0 :=
  cnf_triv [[16]]

theorem s_Q3_adj_p_13 : FcLB (evalCNF [[16, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_12

theorem s_Q3_adj_p_14 : FcLB (evalCNF [[14], [16, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_15 : FcLB (evalCNF [[14, 15], [16, 17]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_14

theorem s_Q3_adj_p_16 : FcLB (evalCNF [[12], [14, 15], [16, 17]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_15

theorem s_Q3_adj_p_17 : FcLB (evalCNF [[11], [16, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_18 : FcLB (evalCNF [[11, 12], [16, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_17

theorem s_Q3_adj_p_19 : FcLB (evalCNF [[15], [11, 12], [16, 17]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_18

theorem s_Q3_adj_p_20 : FcLB (evalCNF [[15], [16, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_21 : FcLB (evalCNF [[12], [15], [16, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_20

theorem s_Q3_adj_p_22 : FcLB (evalCNF [[11, 12], [14, 15], [16, 17], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_10 s_Q3_adj_p_11 s_Q3_adj_p_16 s_Q3_adj_p_19 s_Q3_adj_p_21

theorem s_Q3_adj_p_23 : FcLB (evalCNF [[11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_9 s_Q3_adj_p_22

theorem s_Q3_adj_p_24 : FcLB (evalCNF [[11, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_23

theorem s_Q3_adj_p_25 : FcLB (evalCNF [[11, 12], [11, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_26 : FcLB (evalCNF [[15], [11, 12], [11, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_25

theorem s_Q3_adj_p_27 : FcLB (evalCNF [[11, 12], [11, 13], [13, 17], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_28 : FcLB (evalCNF [[11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_26 s_Q3_adj_p_27

theorem s_Q3_adj_p_29 : FcLB (evalCNF [[13, 17], [14, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_30 : FcLB (evalCNF [[11, 12], [14, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_31 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Q3_adj_p_32 : FcLB (evalCNF [[13, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_31

theorem s_Q3_adj_p_33 : FcLB (evalCNF [[14], [13, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_34 : FcLB (evalCNF [[13, 17], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_33

theorem s_Q3_adj_p_35 : FcLB (evalCNF [[12], [13, 17], [14, 15]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_34

theorem s_Q3_adj_p_36 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Q3_adj_p_37 : FcLB (evalCNF [[14, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_36

theorem s_Q3_adj_p_38 : FcLB (evalCNF [[11], [14, 15]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_37

theorem s_Q3_adj_p_39 : FcLB (evalCNF [[11, 12], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_38

theorem s_Q3_adj_p_40 : FcLB (evalCNF [[17], [11, 12], [14, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_39

theorem s_Q3_adj_p_41 : FcLB (evalCNF [[17], [14, 15]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_37

theorem s_Q3_adj_p_42 : FcLB (evalCNF [[12], [17], [14, 15]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_41

theorem s_Q3_adj_p_43 : FcLB (evalCNF [[11, 12], [13, 17], [14, 15], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_29 s_Q3_adj_p_30 s_Q3_adj_p_35 s_Q3_adj_p_40 s_Q3_adj_p_42

theorem s_Q3_adj_p_44 : FcLB (evalCNF [[11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_28 s_Q3_adj_p_43

theorem s_Q3_adj_p_45 : FcLB (evalCNF [[11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_44

theorem s_Q3_adj_p_46 : FcLB (evalCNF [[14, 15], [15, 17], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_47 : FcLB (evalCNF [[10], [14, 15], [15, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_46

theorem s_Q3_adj_p_48 : FcLB (evalCNF [[14, 15], [15, 17], [16, 17], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_49 : FcLB (evalCNF [[9, 10], [14, 15], [15, 17], [16, 17], [10, 14, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_47 s_Q3_adj_p_48

theorem s_Q3_adj_p_50 : FcLB (evalCNF [[14, 15], [16, 17], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_51 : FcLB (evalCNF [[9, 10], [16, 17], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_52 : FcLB (evalCNF [[10], [14, 15], [16, 17]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_15

theorem s_Q3_adj_p_53 : FcLB (evalCNF [[9], [16, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_54 : FcLB (evalCNF [[9, 10], [16, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_53

theorem s_Q3_adj_p_55 : FcLB (evalCNF [[14], [9, 10], [16, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_54

theorem s_Q3_adj_p_56 : FcLB (evalCNF [[10], [14], [16, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_14

theorem s_Q3_adj_p_57 : FcLB (evalCNF [[9, 10], [14, 15], [16, 17], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_50 s_Q3_adj_p_51 s_Q3_adj_p_52 s_Q3_adj_p_55 s_Q3_adj_p_56

theorem s_Q3_adj_p_58 : FcLB (evalCNF [[9, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_49 s_Q3_adj_p_57

theorem s_Q3_adj_p_59 : FcLB (evalCNF [[9, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_58

theorem s_Q3_adj_p_60 : FcLB (evalCNF [[9, 10], [9, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_61 : FcLB (evalCNF [[14], [9, 10], [9, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_60

theorem s_Q3_adj_p_62 : FcLB (evalCNF [[9, 10], [9, 13], [13, 16], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_63 : FcLB (evalCNF [[9, 10], [9, 13], [13, 16], [14, 15], [10, 14, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_61 s_Q3_adj_p_62

theorem s_Q3_adj_p_64 : FcLB (evalCNF [[13, 16], [14, 15], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_65 : FcLB (evalCNF [[9, 10], [14, 15], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_66 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Q3_adj_p_67 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_66

theorem s_Q3_adj_p_68 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_67

theorem s_Q3_adj_p_69 : FcLB (evalCNF [[13, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_68

theorem s_Q3_adj_p_70 : FcLB (evalCNF [[10], [13, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_69

theorem s_Q3_adj_p_71 : FcLB (evalCNF [[9], [14, 15]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_37

theorem s_Q3_adj_p_72 : FcLB (evalCNF [[9, 10], [14, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_71

theorem s_Q3_adj_p_73 : FcLB (evalCNF [[16], [9, 10], [14, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_72

theorem s_Q3_adj_p_74 : FcLB (evalCNF [[16], [14, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_37

theorem s_Q3_adj_p_75 : FcLB (evalCNF [[10], [16], [14, 15]]) 3 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_74

theorem s_Q3_adj_p_76 : FcLB (evalCNF [[9, 10], [13, 16], [14, 15], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_64 s_Q3_adj_p_65 s_Q3_adj_p_70 s_Q3_adj_p_73 s_Q3_adj_p_75

theorem s_Q3_adj_p_77 : FcLB (evalCNF [[9, 10], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_63 s_Q3_adj_p_76

theorem s_Q3_adj_p_78 : FcLB (evalCNF [[9, 10], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_77

theorem s_Q3_adj_p_79 : FcLB (evalCNF [[9], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_9

theorem s_Q3_adj_p_80 : FcLB (evalCNF [[9, 11], [11, 12], [14, 15], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_22

theorem s_Q3_adj_p_81 : FcLB (evalCNF [[11], [9, 10], [14, 15], [15, 17], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_49

theorem s_Q3_adj_p_82 : FcLB (evalCNF [[9, 10], [9, 11], [14, 15], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_57

theorem s_Q3_adj_p_83 : FcLB (evalCNF [[9, 10], [10, 16], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_84 : FcLB (evalCNF [[11], [9, 10], [10, 16], [16, 17]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_83

theorem s_Q3_adj_p_85 : FcLB (evalCNF [[9, 10], [9, 11], [10, 16], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_86 : FcLB (evalCNF [[9, 10], [9, 11], [10, 16], [11, 12], [16, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_84 s_Q3_adj_p_85

theorem s_Q3_adj_p_87 : FcLB (evalCNF [[15], [9, 10], [9, 11], [10, 16], [11, 12], [16, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_86

theorem s_Q3_adj_p_88 : FcLB (evalCNF [[11, 12], [12, 17], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_89 : FcLB (evalCNF [[9], [11, 12], [12, 17], [16, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_88

theorem s_Q3_adj_p_90 : FcLB (evalCNF [[9, 11], [11, 12], [12, 17], [16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_91 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 17], [16, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_89 s_Q3_adj_p_90

theorem s_Q3_adj_p_92 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [16, 17], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_91

theorem s_Q3_adj_p_93 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12], [12, 17], [16, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_91

theorem s_Q3_adj_p_94 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [16, 17], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_86

theorem s_Q3_adj_p_95 : FcLB (evalCNF [[9, 10], [10, 14], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_96 : FcLB (evalCNF [[11], [9, 10], [10, 14], [14, 15]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_95

theorem s_Q3_adj_p_97 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_98 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 15]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_96 s_Q3_adj_p_97

theorem s_Q3_adj_p_99 : FcLB (evalCNF [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 15]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_98

theorem s_Q3_adj_p_100 : FcLB (evalCNF [[11, 12], [12, 15], [14, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_101 : FcLB (evalCNF [[9], [11, 12], [12, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_100

theorem s_Q3_adj_p_102 : FcLB (evalCNF [[9, 11], [11, 12], [12, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_103 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [12, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_101 s_Q3_adj_p_102

theorem s_Q3_adj_p_104 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_103

theorem s_Q3_adj_p_105 : FcLB (evalCNF [[16], [9, 10], [9, 11], [11, 12], [12, 15], [14, 15]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_103

theorem s_Q3_adj_p_106 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_98

theorem s_Q3_adj_p_107 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 11 :=
  have hn : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 9 false = [[10], [11], [14, 15], [16, 17], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [14, 15], [16, 17], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 9 true = [[11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 10 false = [[9], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [14, 15], [14, 16], [16, 17], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 10 true = [[9, 11], [11, 12], [14, 15], [16, 17], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [14, 15], [16, 17], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 11 false = [[9], [12], [14, 15], [16, 17], [10, 14, 16]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [14, 15], [16, 17], [10, 14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 11 true = [[9, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 12 false = [[11], [9, 10], [14, 15], [15, 17], [16, 17], [10, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 10], [14, 15], [15, 17], [16, 17], [10, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 12 true = [[9, 10], [9, 11], [14, 15], [16, 17], [10, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [14, 15], [16, 17], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 14 false = [[15], [9, 10], [9, 11], [10, 16], [11, 12], [16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 10], [9, 11], [10, 16], [11, 12], [16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 14 true = [[9, 10], [9, 11], [11, 12], [16, 17], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 11], [11, 12], [16, 17], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 15 false = [[14], [9, 10], [9, 11], [11, 12], [12, 17], [16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [9, 10], [9, 11], [11, 12], [12, 17], [16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 15 true = [[9, 10], [9, 11], [11, 12], [16, 17], [10, 14, 16]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 11], [11, 12], [16, 17], [10, 14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 16 false = [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 16 true = [[9, 10], [9, 11], [11, 12], [14, 15], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 15], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 17 false = [[16], [9, 10], [9, 11], [11, 12], [12, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[16], [9, 10], [9, 11], [11, 12], [12, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] 17 true = [[9, 10], [9, 11], [11, 12], [14, 15], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 15], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_93) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_94) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_104) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_106) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_23)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_79) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_80)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_93) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_94) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_104) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_106) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_58)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_81) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_82)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_87) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_92)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_93) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_93) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_94) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_94)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_93) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_93) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_94) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_94)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_104) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_104)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_108 : FcLB (evalCNF [[11, 12], [12, 17], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_109 : FcLB (evalCNF [[9], [11, 12], [12, 17], [13, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_108

theorem s_Q3_adj_p_110 : FcLB (evalCNF [[11, 12], [12, 17], [13, 17], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_111 : FcLB (evalCNF [[9, 10], [11, 12], [12, 17], [13, 17], [9, 11, 13]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_109 s_Q3_adj_p_110

theorem s_Q3_adj_p_112 : FcLB (evalCNF [[11, 12], [13, 17], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_113 : FcLB (evalCNF [[9, 10], [13, 17], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_114 : FcLB (evalCNF [[11], [13, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_115 : FcLB (evalCNF [[11, 12], [13, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_114

theorem s_Q3_adj_p_116 : FcLB (evalCNF [[9], [11, 12], [13, 17]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_115

theorem s_Q3_adj_p_117 : FcLB (evalCNF [[9], [13, 17]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_32

theorem s_Q3_adj_p_118 : FcLB (evalCNF [[9, 10], [13, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_117

theorem s_Q3_adj_p_119 : FcLB (evalCNF [[11], [9, 10], [13, 17]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_118

theorem s_Q3_adj_p_120 : FcLB (evalCNF [[9], [11], [13, 17]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_114

theorem s_Q3_adj_p_121 : FcLB (evalCNF [[9, 10], [11, 12], [13, 17], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_112 s_Q3_adj_p_113 s_Q3_adj_p_116 s_Q3_adj_p_119 s_Q3_adj_p_120

theorem s_Q3_adj_p_122 : FcLB (evalCNF [[9, 10], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_111 s_Q3_adj_p_121

theorem s_Q3_adj_p_123 : FcLB (evalCNF [[9, 10], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_122

theorem s_Q3_adj_p_124 : FcLB (evalCNF [[9, 10], [10, 16], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_125 : FcLB (evalCNF [[11], [9, 10], [10, 16], [13, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_124

theorem s_Q3_adj_p_126 : FcLB (evalCNF [[9, 10], [10, 16], [13, 16], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_127 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [13, 16], [9, 11, 13]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_125 s_Q3_adj_p_126

theorem s_Q3_adj_p_128 : FcLB (evalCNF [[11, 12], [13, 16], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_129 : FcLB (evalCNF [[9, 10], [13, 16], [9, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_130 : FcLB (evalCNF [[11], [13, 16]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_67

theorem s_Q3_adj_p_131 : FcLB (evalCNF [[11, 12], [13, 16]]) 3 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_130

theorem s_Q3_adj_p_132 : FcLB (evalCNF [[9], [11, 12], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_131

theorem s_Q3_adj_p_133 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_67

theorem s_Q3_adj_p_134 : FcLB (evalCNF [[9, 10], [13, 16]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_133

theorem s_Q3_adj_p_135 : FcLB (evalCNF [[11], [9, 10], [13, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_134

theorem s_Q3_adj_p_136 : FcLB (evalCNF [[9], [11], [13, 16]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_130

theorem s_Q3_adj_p_137 : FcLB (evalCNF [[9, 10], [11, 12], [13, 16], [9, 11, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 12) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_128 s_Q3_adj_p_129 s_Q3_adj_p_132 s_Q3_adj_p_135 s_Q3_adj_p_136

theorem s_Q3_adj_p_138 : FcLB (evalCNF [[9, 10], [11, 12], [13, 16], [9, 11, 13], [10, 14, 16]]) 9 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_127 s_Q3_adj_p_137

theorem s_Q3_adj_p_139 : FcLB (evalCNF [[9, 10], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_138

theorem s_Q3_adj_p_140 : FcLB (evalCNF [[10], [11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_28

theorem s_Q3_adj_p_141 : FcLB (evalCNF [[10, 14], [11, 12], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_43

theorem s_Q3_adj_p_142 : FcLB (evalCNF [[9, 10], [9, 13], [13, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_143 : FcLB (evalCNF [[14], [9, 10], [9, 13], [13, 17]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_142

theorem s_Q3_adj_p_144 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [13, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_145 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14], [13, 17], [14, 15]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_143 s_Q3_adj_p_144

theorem s_Q3_adj_p_146 : FcLB (evalCNF [[12], [9, 10], [9, 13], [10, 14], [13, 17], [14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_145

theorem s_Q3_adj_p_147 : FcLB (evalCNF [[13, 17], [14, 15], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_148 : FcLB (evalCNF [[10], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_147

theorem s_Q3_adj_p_149 : FcLB (evalCNF [[10, 14], [13, 17], [14, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_150 : FcLB (evalCNF [[9, 10], [10, 14], [13, 17], [14, 15], [15, 17]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_148 s_Q3_adj_p_149

theorem s_Q3_adj_p_151 : FcLB (evalCNF [[9, 10], [10, 14], [13, 17], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_150

theorem s_Q3_adj_p_152 : FcLB (evalCNF [[11], [9, 10], [10, 14], [13, 17], [14, 15], [15, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_150

theorem s_Q3_adj_p_153 : FcLB (evalCNF [[9, 10], [10, 14], [13, 17], [14, 15], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_145

theorem s_Q3_adj_p_154 : FcLB (evalCNF [[10], [11, 12], [12, 15], [14, 15]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_100

theorem s_Q3_adj_p_155 : FcLB (evalCNF [[10, 14], [11, 12], [12, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_156 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [12, 15], [14, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_154 s_Q3_adj_p_155

theorem s_Q3_adj_p_157 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [14, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_156

theorem s_Q3_adj_p_158 : FcLB (evalCNF [[14], [9, 10], [11, 12], [12, 17], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_111

theorem s_Q3_adj_p_159 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [13, 17], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_121

theorem s_Q3_adj_p_160 : FcLB (evalCNF [[13], [9, 10], [10, 14], [11, 12], [12, 15], [14, 15]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_156

theorem s_Q3_adj_p_161 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [14, 15], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_98

theorem s_Q3_adj_p_162 : FcLB (evalCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]]) 11 :=
  have hn : isNormCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 9 false = [[10], [11, 12], [11, 13], [13, 17], [14, 15], [12, 15, 17]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 9 true = [[10, 14], [11, 12], [13, 17], [14, 15], [12, 15, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 10 false = [[9], [14], [11, 12], [13, 17], [12, 15, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [14], [11, 12], [13, 17], [12, 15, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 10 true = [[11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 11 false = [[12], [9, 10], [9, 13], [10, 14], [13, 17], [14, 15]] := rfl
  have hn0_11 : isNormCNF [[12], [9, 10], [9, 13], [10, 14], [13, 17], [14, 15]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 11 true = [[9, 10], [10, 14], [13, 17], [14, 15], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [10, 14], [13, 17], [14, 15], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 12 false = [[11], [9, 10], [10, 14], [13, 17], [14, 15], [15, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 10], [10, 14], [13, 17], [14, 15], [15, 17]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 12 true = [[9, 10], [10, 14], [13, 17], [14, 15], [9, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [10, 14], [13, 17], [14, 15], [9, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 13 false = [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 15]] := rfl
  have hn0_13 : isNormCNF [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 13 true = [[9, 10], [10, 14], [11, 12], [14, 15], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [10, 14], [11, 12], [14, 15], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 14 false = [[10], [15], [11, 12], [13, 17], [9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [15], [11, 12], [13, 17], [9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 14 true = [[9, 10], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [11, 12], [13, 17], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 15 false = [[14], [9, 10], [11, 12], [12, 17], [13, 17], [9, 11, 13]] := rfl
  have hn0_15 : isNormCNF [[14], [9, 10], [11, 12], [12, 17], [13, 17], [9, 11, 13]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 15 true = [[9, 10], [10, 14], [11, 12], [13, 17], [9, 11, 13]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [10, 14], [11, 12], [13, 17], [9, 11, 13]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 17 false = [[13], [9, 10], [10, 14], [11, 12], [12, 15], [14, 15]] := rfl
  have hn0_17 : isNormCNF [[13], [9, 10], [10, 14], [11, 12], [12, 15], [14, 15]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] 17 true = [[9, 10], [10, 14], [11, 12], [14, 15], [9, 11, 13]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [10, 14], [11, 12], [14, 15], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14, 15, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_140) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_141)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_122) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_158) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_159) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_160) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_161) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_44)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_146) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_151)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_152) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_153)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_99) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_157)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_158) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_159) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_122) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_122)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_160) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_161) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_122) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_122)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_158) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_158) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_159) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_159)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_163 : FcLB (evalCNF [[15], [11, 12], [11, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_1

theorem s_Q3_adj_p_164 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15], [13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_165 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_163 s_Q3_adj_p_164

theorem s_Q3_adj_p_166 : FcLB (evalCNF [[10], [11, 12], [11, 13], [12, 15], [13, 16], [14, 15]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_165

theorem s_Q3_adj_p_167 : FcLB (evalCNF [[13, 16], [14, 15], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_168 : FcLB (evalCNF [[12], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_167

theorem s_Q3_adj_p_169 : FcLB (evalCNF [[12, 15], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_170 : FcLB (evalCNF [[11, 12], [12, 15], [13, 16], [14, 15], [14, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_168 s_Q3_adj_p_169

theorem s_Q3_adj_p_171 : FcLB (evalCNF [[11, 12], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_170

theorem s_Q3_adj_p_172 : FcLB (evalCNF [[9], [11, 12], [12, 15], [13, 16], [14, 15], [14, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_170

theorem s_Q3_adj_p_173 : FcLB (evalCNF [[11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_165

theorem s_Q3_adj_p_174 : FcLB (evalCNF [[12], [9, 10], [9, 13], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_63

theorem s_Q3_adj_p_175 : FcLB (evalCNF [[9, 10], [12, 15], [13, 16], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_76

theorem s_Q3_adj_p_176 : FcLB (evalCNF [[9, 10], [11, 12], [12, 15], [14, 15], [10, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_156

theorem s_Q3_adj_p_177 : FcLB (evalCNF [[15], [9, 10], [10, 16], [11, 12], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_127

theorem s_Q3_adj_p_178 : FcLB (evalCNF [[9, 10], [11, 12], [12, 15], [13, 16], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_137

theorem s_Q3_adj_p_179 : FcLB (evalCNF [[9, 10], [11, 12], [12, 15], [14, 15], [9, 11, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_103

theorem s_Q3_adj_p_180 : FcLB (evalCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]]) 11 :=
  have hn : isNormCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 9 false = [[10], [11, 12], [11, 13], [12, 15], [13, 16], [14, 15]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 9 true = [[11, 12], [12, 15], [13, 16], [14, 15], [10, 14, 16]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 10 false = [[9], [11, 12], [12, 15], [13, 16], [14, 15], [14, 16]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [12, 15], [13, 16], [14, 15], [14, 16]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 10 true = [[11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 11 false = [[12], [9, 10], [9, 13], [13, 16], [14, 15], [10, 14, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [9, 10], [9, 13], [13, 16], [14, 15], [10, 14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 11 true = [[9, 10], [12, 15], [13, 16], [14, 15], [10, 14, 16]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [12, 15], [13, 16], [14, 15], [10, 14, 16]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 12 false = [[11], [15], [9, 10], [13, 16], [10, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [15], [9, 10], [13, 16], [10, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 12 true = [[9, 10], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 13 false = [[16], [9, 10], [9, 11], [11, 12], [12, 15], [14, 15]] := rfl
  have hn0_13 : isNormCNF [[16], [9, 10], [9, 11], [11, 12], [12, 15], [14, 15]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 13 true = [[9, 10], [11, 12], [12, 15], [14, 15], [10, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [11, 12], [12, 15], [14, 15], [10, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 14 false = [[15], [9, 10], [10, 16], [11, 12], [13, 16], [9, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 10], [10, 16], [11, 12], [13, 16], [9, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 14 true = [[9, 10], [11, 12], [12, 15], [13, 16], [9, 11, 13]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [11, 12], [12, 15], [13, 16], [9, 11, 13]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 15 false = [[12], [14], [9, 10], [13, 16], [9, 11, 13]] := rfl
  have hn0_15 : isNormCNF [[12], [14], [9, 10], [13, 16], [9, 11, 13]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 15 true = [[9, 10], [11, 12], [13, 16], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [11, 12], [13, 16], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 16 false = [[13], [9, 10], [10, 14], [11, 12], [12, 15], [14, 15]] := rfl
  have hn0_16 : isNormCNF [[13], [9, 10], [10, 14], [11, 12], [12, 15], [14, 15]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] 16 true = [[9, 10], [11, 12], [12, 15], [14, 15], [9, 11, 13]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [11, 12], [12, 15], [14, 15], [9, 11, 13]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_166) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_171)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_172) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_173)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_174) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_175)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_177) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_178) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_138) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_160) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_179) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_77)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_105) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_176)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_177) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_177) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_178) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_178)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_177) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_177) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_178) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_178)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_160) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_179) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_138) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_138)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_181 : FcLB (evalCNF [[14, 15], [14, 16], [15, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_182 : FcLB (evalCNF [[14, 15], [14, 16], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_167

theorem s_Q3_adj_p_183 : FcLB (evalCNF [[14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_181 s_Q3_adj_p_182

theorem s_Q3_adj_p_184 : FcLB (evalCNF [[11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_183

theorem s_Q3_adj_p_185 : FcLB (evalCNF [[9], [11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_184

theorem s_Q3_adj_p_186 : FcLB (evalCNF [[9, 10], [9, 13], [10, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_187 : FcLB (evalCNF [[9, 10], [9, 13], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_60

theorem s_Q3_adj_p_188 : FcLB (evalCNF [[9, 10], [9, 13], [10, 14, 16], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_186 s_Q3_adj_p_187

theorem s_Q3_adj_p_189 : FcLB (evalCNF [[9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_188

theorem s_Q3_adj_p_190 : FcLB (evalCNF [[12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_189

theorem s_Q3_adj_p_191 : FcLB (evalCNF [[14, 15], [15, 17], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_147

theorem s_Q3_adj_p_192 : FcLB (evalCNF [[14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_181 s_Q3_adj_p_191

theorem s_Q3_adj_p_193 : FcLB (evalCNF [[9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_192

theorem s_Q3_adj_p_194 : FcLB (evalCNF [[11], [9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_193

theorem s_Q3_adj_p_195 : FcLB (evalCNF [[9, 10], [10, 16], [13, 16, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_124

theorem s_Q3_adj_p_196 : FcLB (evalCNF [[9, 10], [10, 16], [9, 11, 13], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_186 s_Q3_adj_p_195

theorem s_Q3_adj_p_197 : FcLB (evalCNF [[9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_196

theorem s_Q3_adj_p_198 : FcLB (evalCNF [[15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_197

theorem s_Q3_adj_p_199 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 9 false = [[10], [11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[10], [11, 12], [11, 13], [14, 15], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 9 true = [[11, 12], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 false = [[9], [11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 10 true = [[11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[11, 12], [14, 15], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 11 false = [[12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[12], [9, 10], [9, 13], [14, 15], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 11 true = [[9, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 false = [[11], [9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 12 true = [[9, 10], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [14, 15], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 false = [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] := rfl
  have hn0_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 13 true = [[9, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [11, 12], [14, 15], [10, 14, 16], [12, 15, 17]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 false = [[15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[15], [9, 10], [10, 16], [11, 12], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 14 true = [[9, 10], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [11, 12], [9, 11, 13], [12, 15, 17], [13, 16, 17]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 false = [[14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] := rfl
  have hn0_15 : isNormCNF [[14], [9, 10], [11, 12], [12, 17], [9, 11, 13], [13, 16, 17]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 15 true = [[9, 10], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [11, 12], [9, 11, 13], [10, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 false = [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[9, 10], [10, 14], [11, 12], [13, 17], [14, 15], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 16 true = [[9, 10], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 false = [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[9, 10], [11, 12], [12, 15], [13, 16], [14, 15], [9, 11, 13], [10, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [13, 16, 17]] 17 true = [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14, 15, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5 rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5 rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5 rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5 rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_5 rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km4 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_24)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185 rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185 rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185 rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_185 rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km4 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_45)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190 rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190 rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_190 rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km4 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km4 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_59)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194 rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_194 rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km4 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km4 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_78)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km3 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_107)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_198 rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km4 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_123)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km4 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km4 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_139)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_180) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_adj_p_162)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_200 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [12, 15, 17], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_199

theorem s_Q3_adj_p_201 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_200

theorem s_Q3_adj_p_202 : FcLB (evalCNF [[9, 10], [11, 12], [14, 15], [9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_201

theorem s_Q3_adj_p_203 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_202

theorem s_Q3_adj_p_204 : FcLB (evalCNF [[9, 10], [11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_203

theorem s_Q3_adj_p_205 : FcLB (evalCNF [[9, 10], [2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 19 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_204

theorem s_Q3_adj_p_206 : FcLB (evalCNF [[14, 15], [14, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_207 : FcLB (evalCNF [[13], [14, 15], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_206

theorem s_Q3_adj_p_208 : FcLB (evalCNF [[12], [13], [14, 15], [14, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_207

theorem s_Q3_adj_p_209 : FcLB (evalCNF [[11, 13], [13, 16], [14, 15], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_210 : FcLB (evalCNF [[11, 12], [12, 15], [14, 15], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_211 : FcLB (evalCNF [[11, 12], [11, 13], [13, 16], [14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_212 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15], [14, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_213 : FcLB (evalCNF [[13, 16], [14, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_214 : FcLB (evalCNF [[15], [13, 16], [14, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_213

theorem s_Q3_adj_p_215 : FcLB (evalCNF [[11], [15], [13, 16], [14, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_214

theorem s_Q3_adj_p_216 : FcLB (evalCNF [[12, 15], [14, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_217 : FcLB (evalCNF [[16], [12, 15], [14, 15]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_216

theorem s_Q3_adj_p_218 : FcLB (evalCNF [[11], [16], [12, 15], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_217

theorem s_Q3_adj_p_219 : FcLB (evalCNF [[11, 12], [11, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_220 : FcLB (evalCNF [[16], [11, 12], [11, 13]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_219

theorem s_Q3_adj_p_221 : FcLB (evalCNF [[15], [16], [11, 12], [11, 13]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_220

theorem s_Q3_adj_p_222 : FcLB (evalCNF [[11, 13], [13, 16]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Q3_adj_p_223 : FcLB (evalCNF [[14], [11, 13], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_222

theorem s_Q3_adj_p_224 : FcLB (evalCNF [[12], [14], [11, 13], [13, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_223

theorem s_Q3_adj_p_225 : FcLB (evalCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]]) 8 :=
  have hn : isNormCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 11 false = [[12], [13], [14, 15], [14, 16]] := rfl
  have hn0_11 : isNormCNF [[12], [13], [14, 15], [14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 11 true = [[12, 15], [13, 16], [14, 15], [14, 16]] := rfl
  have hr0_12 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 12 false = [[11], [15], [13, 16], [14, 16]] := rfl
  have hn0_12 : isNormCNF [[11], [15], [13, 16], [14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 12 true = [[11, 13], [13, 16], [14, 15], [14, 16]] := rfl
  have hn1_12 : isNormCNF [[11, 13], [13, 16], [14, 15], [14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 13 false = [[11], [16], [12, 15], [14, 15]] := rfl
  have hn0_13 : isNormCNF [[11], [16], [12, 15], [14, 15]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 13 true = [[11, 12], [12, 15], [14, 15], [14, 16]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [12, 15], [14, 15], [14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 14 false = [[15], [16], [11, 12], [11, 13]] := rfl
  have hn0_14 : isNormCNF [[15], [16], [11, 12], [11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 14 true = [[11, 12], [11, 13], [12, 15], [13, 16]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [11, 13], [12, 15], [13, 16]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 15 false = [[12], [14], [11, 13], [13, 16]] := rfl
  have hn0_15 : isNormCNF [[12], [14], [11, 13], [13, 16]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 15 true = [[11, 12], [11, 13], [13, 16], [14, 16]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [11, 13], [13, 16], [14, 16]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 16 false = [[13], [14], [11, 12], [12, 15]] := rfl
  have hn0_16 : isNormCNF [[13], [14], [11, 12], [12, 15]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [11, 13], [12, 15], [13, 16], [14, 15], [14, 16]] 16 true = [[11, 12], [11, 13], [12, 15], [14, 15]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [11, 13], [12, 15], [14, 15]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_208 rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_208 rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_208 rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_208 rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_211) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_208 rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_212) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_169)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_215 rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_215 rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_215 rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_211) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_215 rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_212) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_209)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_218 rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_218 rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_211) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_218 rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km2_d2 hn hn0_13 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_212) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_210)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_221 rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_211) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_221 rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_212) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_164)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_224 rfl (le_of_ble rfl) s_Q3_adj_p_211) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_212) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_211) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_adj_p_211)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Q3_adj_p_226 : FcLB (evalCNF [[11, 12], [11, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_225

theorem s_Q3_adj_p_227 : FcLB (evalCNF [[11, 12], [11, 13], [14, 15], [5, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_226

theorem s_Q3_adj_p_228 : FcLB (evalCNF [[11, 12], [14, 15], [16, 17], [5, 14, 16], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_9 s_Q3_adj_p_22

theorem s_Q3_adj_p_229 : FcLB (evalCNF [[11, 12], [14, 15], [5, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_228

theorem s_Q3_adj_p_230 : FcLB (evalCNF [[11, 12], [14, 15], [3, 11, 13], [5, 14, 16], [12, 15, 17], [13, 16, 17]]) 12 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_227 s_Q3_adj_p_229

theorem s_Q3_adj_p_231 : FcLB (evalCNF [[11, 12], [14, 15], [3, 11, 13], [5, 14, 16], [12, 15, 17], [7, 13, 16, 17]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_230

theorem s_Q3_adj_p_232 : FcLB (evalCNF [[11, 12], [14, 15], [3, 11, 13], [5, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_231

theorem s_Q3_adj_p_233 : FcLB (evalCNF [[11, 12], [3, 11, 13], [4, 14, 15], [5, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_232

theorem s_Q3_adj_p_234 : FcLB (evalCNF [[2, 11, 12], [3, 11, 13], [4, 14, 15], [5, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_233

theorem s_Q3_adj_p_235 : FcLB (evalCNF [[2, 11, 12], [3, 11, 13], [4, 14, 15], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_234

theorem s_Q3_adj_p_236 : FcLB (evalCNF [[2, 11, 12], [4, 14, 15], [3, 9, 11, 13], [5, 10, 14, 16], [6, 12, 15, 17], [7, 13, 16, 17]]) 18 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_235

theorem s_Q3_adj_p_237 : FcLB (evalCNF [[1], [11, 12], [11, 13], [14, 15], [14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_226

theorem s_Q3_adj_p_238 : FcLB (evalCNF [[11, 12], [11, 13], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_226

theorem s_Q3_adj_p_239 : FcLB (evalCNF [[1, 10], [14, 15], [15, 17], [16, 17], [10, 14, 16]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_47 s_Q3_adj_p_48

theorem s_Q3_adj_p_240 : FcLB (evalCNF [[1, 10], [16, 17], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_adj_p_241 : FcLB (evalCNF [[1], [16, 17]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_13

theorem s_Q3_adj_p_242 : FcLB (evalCNF [[1, 10], [16, 17]]) 3 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_241

theorem s_Q3_adj_p_243 : FcLB (evalCNF [[14], [1, 10], [16, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_242

theorem s_Q3_adj_p_244 : FcLB (evalCNF [[1, 10], [14, 15], [16, 17], [10, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_adj_p_50 s_Q3_adj_p_240 s_Q3_adj_p_52 s_Q3_adj_p_243 s_Q3_adj_p_56

theorem s_Q3_adj_p_245 : FcLB (evalCNF [[1, 10], [14, 15], [16, 17], [10, 14, 16], [12, 15, 17]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_adj_p_239 s_Q3_adj_p_244

theorem s_Q3_adj_p_246 : FcLB (evalCNF [[1, 10], [14, 15], [10, 14, 16], [12, 15, 17], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_245

theorem s_Q3_adj_p_247 : FcLB (evalCNF [[1, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_192

theorem s_Q3_adj_p_248 : FcLB (evalCNF [[11], [1, 10], [14, 15], [15, 17], [10, 14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_adj_p_247

theorem s_Q3_adj_p_249 : FcLB (evalCNF [[1, 10], [14, 15], [10, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

end FcKernel.Certs
