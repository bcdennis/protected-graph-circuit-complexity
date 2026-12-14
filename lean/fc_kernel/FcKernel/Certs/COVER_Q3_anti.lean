import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_Q3_anti_0 : FcLB (evalCNF [[2, 3], [3, 9], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_1 : FcLB (evalCNF [[4], [2, 3], [3, 9], [6, 9]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_0

theorem s_COVER_Q3_anti_2 : FcLB (evalCNF [[2, 3], [3, 9], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_3 : FcLB (evalCNF [[2, 3], [3, 9], [4, 5], [6, 9], [2, 4, 6]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_1 s_COVER_Q3_anti_2

theorem s_COVER_Q3_anti_4 : FcLB (evalCNF [[4, 5], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_5 : FcLB (evalCNF [[2, 3], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_6 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_COVER_Q3_anti_7 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_6

theorem s_COVER_Q3_anti_8 : FcLB (evalCNF [[4], [6, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_7

theorem s_COVER_Q3_anti_9 : FcLB (evalCNF [[4, 5], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_8

theorem s_COVER_Q3_anti_10 : FcLB (evalCNF [[2], [4, 5], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_9

theorem s_COVER_Q3_anti_11 : FcLB (evalCNF [[2], [6, 9]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_7

theorem s_COVER_Q3_anti_12 : FcLB (evalCNF [[2, 3], [6, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_11

theorem s_COVER_Q3_anti_13 : FcLB (evalCNF [[4], [2, 3], [6, 9]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_12

theorem s_COVER_Q3_anti_14 : FcLB (evalCNF [[2], [4], [6, 9]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_8

theorem s_COVER_Q3_anti_15 : FcLB (evalCNF [[2, 3], [4, 5], [6, 9], [2, 4, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_4 s_COVER_Q3_anti_5 s_COVER_Q3_anti_10 s_COVER_Q3_anti_13 s_COVER_Q3_anti_14

theorem s_COVER_Q3_anti_16 : FcLB (evalCNF [[2, 3], [4, 5], [6, 9], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_3 s_COVER_Q3_anti_15

theorem s_COVER_Q3_anti_17 : FcLB (evalCNF [[2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_16

theorem s_COVER_Q3_anti_18 : FcLB (evalCNF [[1], [2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_17

theorem s_COVER_Q3_anti_19 : FcLB (evalCNF [[2, 3], [2, 6], [6, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_20 : FcLB (evalCNF [[7], [2, 3], [2, 6], [6, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_19

theorem s_COVER_Q3_anti_21 : FcLB (evalCNF [[2, 3], [2, 6], [6, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_22 : FcLB (evalCNF [[2, 3], [2, 6], [6, 9], [7, 8], [3, 7, 9]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_20 s_COVER_Q3_anti_21

theorem s_COVER_Q3_anti_23 : FcLB (evalCNF [[6, 9], [7, 8], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_24 : FcLB (evalCNF [[2, 3], [7, 8], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_25 : FcLB (evalCNF [[7], [6, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_7

theorem s_COVER_Q3_anti_26 : FcLB (evalCNF [[6, 9], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_25

theorem s_COVER_Q3_anti_27 : FcLB (evalCNF [[3], [6, 9], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_26

theorem s_COVER_Q3_anti_28 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_anti_29 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_28

theorem s_COVER_Q3_anti_30 : FcLB (evalCNF [[2], [7, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_29

theorem s_COVER_Q3_anti_31 : FcLB (evalCNF [[2, 3], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_30

theorem s_COVER_Q3_anti_32 : FcLB (evalCNF [[9], [2, 3], [7, 8]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_31

theorem s_COVER_Q3_anti_33 : FcLB (evalCNF [[9], [7, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_29

theorem s_COVER_Q3_anti_34 : FcLB (evalCNF [[3], [9], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_33

theorem s_COVER_Q3_anti_35 : FcLB (evalCNF [[2, 3], [6, 9], [7, 8], [3, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_23 s_COVER_Q3_anti_24 s_COVER_Q3_anti_27 s_COVER_Q3_anti_32 s_COVER_Q3_anti_34

theorem s_COVER_Q3_anti_36 : FcLB (evalCNF [[2, 3], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_22 s_COVER_Q3_anti_35

theorem s_COVER_Q3_anti_37 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_36

theorem s_COVER_Q3_anti_38 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_37

theorem s_COVER_Q3_anti_39 : FcLB (evalCNF [[0], [2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_37

theorem s_COVER_Q3_anti_40 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_17

theorem s_COVER_Q3_anti_41 : FcLB (evalCNF [[0, 1], [1, 8], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_42 : FcLB (evalCNF [[4], [0, 1], [1, 8], [5, 8]]) 5 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_41

theorem s_COVER_Q3_anti_43 : FcLB (evalCNF [[0, 1], [1, 8], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_44 : FcLB (evalCNF [[0, 1], [1, 8], [4, 6], [5, 8], [0, 4, 5]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_42 s_COVER_Q3_anti_43

theorem s_COVER_Q3_anti_45 : FcLB (evalCNF [[4, 6], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_46 : FcLB (evalCNF [[0, 1], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_47 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_COVER_Q3_anti_48 : FcLB (evalCNF [[5, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_47

theorem s_COVER_Q3_anti_49 : FcLB (evalCNF [[4], [5, 8]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_48

theorem s_COVER_Q3_anti_50 : FcLB (evalCNF [[4, 6], [5, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_49

theorem s_COVER_Q3_anti_51 : FcLB (evalCNF [[0], [4, 6], [5, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_50

theorem s_COVER_Q3_anti_52 : FcLB (evalCNF [[0], [5, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_48

theorem s_COVER_Q3_anti_53 : FcLB (evalCNF [[0, 1], [5, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_52

theorem s_COVER_Q3_anti_54 : FcLB (evalCNF [[4], [0, 1], [5, 8]]) 4 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_53

theorem s_COVER_Q3_anti_55 : FcLB (evalCNF [[0], [4], [5, 8]]) 3 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_49

theorem s_COVER_Q3_anti_56 : FcLB (evalCNF [[0, 1], [4, 6], [5, 8], [0, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_45 s_COVER_Q3_anti_46 s_COVER_Q3_anti_51 s_COVER_Q3_anti_54 s_COVER_Q3_anti_55

theorem s_COVER_Q3_anti_57 : FcLB (evalCNF [[0, 1], [4, 6], [5, 8], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_44 s_COVER_Q3_anti_56

theorem s_COVER_Q3_anti_58 : FcLB (evalCNF [[0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_57

theorem s_COVER_Q3_anti_59 : FcLB (evalCNF [[3], [0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_58

theorem s_COVER_Q3_anti_60 : FcLB (evalCNF [[0, 1], [0, 5], [5, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_61 : FcLB (evalCNF [[7], [0, 1], [0, 5], [5, 8]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_60

theorem s_COVER_Q3_anti_62 : FcLB (evalCNF [[0, 1], [0, 5], [5, 8], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_63 : FcLB (evalCNF [[0, 1], [0, 5], [5, 8], [7, 9], [1, 7, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_61 s_COVER_Q3_anti_62

theorem s_COVER_Q3_anti_64 : FcLB (evalCNF [[5, 8], [7, 9], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_65 : FcLB (evalCNF [[0, 1], [7, 9], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_66 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_anti_67 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_66

theorem s_COVER_Q3_anti_68 : FcLB (evalCNF [[5], [7, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_67

theorem s_COVER_Q3_anti_69 : FcLB (evalCNF [[5, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_68

theorem s_COVER_Q3_anti_70 : FcLB (evalCNF [[1], [5, 8], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_69

theorem s_COVER_Q3_anti_71 : FcLB (evalCNF [[0], [7, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_67

theorem s_COVER_Q3_anti_72 : FcLB (evalCNF [[0, 1], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_71

theorem s_COVER_Q3_anti_73 : FcLB (evalCNF [[8], [0, 1], [7, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_72

theorem s_COVER_Q3_anti_74 : FcLB (evalCNF [[8], [7, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_67

theorem s_COVER_Q3_anti_75 : FcLB (evalCNF [[1], [8], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_74

theorem s_COVER_Q3_anti_76 : FcLB (evalCNF [[0, 1], [5, 8], [7, 9], [1, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_64 s_COVER_Q3_anti_65 s_COVER_Q3_anti_70 s_COVER_Q3_anti_73 s_COVER_Q3_anti_75

theorem s_COVER_Q3_anti_77 : FcLB (evalCNF [[0, 1], [5, 8], [7, 9], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_63 s_COVER_Q3_anti_76

theorem s_COVER_Q3_anti_78 : FcLB (evalCNF [[0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_77

theorem s_COVER_Q3_anti_79 : FcLB (evalCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_78

theorem s_COVER_Q3_anti_80 : FcLB (evalCNF [[2], [0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_78

theorem s_COVER_Q3_anti_81 : FcLB (evalCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_58

theorem s_COVER_Q3_anti_82 : FcLB (evalCNF [[2, 3], [2, 6], [5, 8], [6, 9], [7, 8], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_22

theorem s_COVER_Q3_anti_83 : FcLB (evalCNF [[0], [2, 3], [2, 6], [5, 8], [6, 9], [7, 8], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_82

theorem s_COVER_Q3_anti_84 : FcLB (evalCNF [[1, 7], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_20 s_COVER_Q3_anti_21

theorem s_COVER_Q3_anti_85 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_84

theorem s_COVER_Q3_anti_86 : FcLB (evalCNF [[5], [0, 1], [1, 7], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_85

theorem s_COVER_Q3_anti_87 : FcLB (evalCNF [[0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [3, 7, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_88 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_89 : FcLB (evalCNF [[0], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_21

theorem s_COVER_Q3_anti_90 : FcLB (evalCNF [[0, 5], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_89

theorem s_COVER_Q3_anti_91 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_83 s_COVER_Q3_anti_86 s_COVER_Q3_anti_87 s_COVER_Q3_anti_88 s_COVER_Q3_anti_90

theorem s_COVER_Q3_anti_92 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [7, 8], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_35

theorem s_COVER_Q3_anti_93 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_92

theorem s_COVER_Q3_anti_94 : FcLB (evalCNF [[2, 3], [6, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_95 : FcLB (evalCNF [[1, 7], [6, 9], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_96 : FcLB (evalCNF [[7], [2, 3], [6, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_12

theorem s_COVER_Q3_anti_97 : FcLB (evalCNF [[1], [6, 9]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_7

theorem s_COVER_Q3_anti_98 : FcLB (evalCNF [[1, 7], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_97

theorem s_COVER_Q3_anti_99 : FcLB (evalCNF [[3], [1, 7], [6, 9]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_98

theorem s_COVER_Q3_anti_100 : FcLB (evalCNF [[3], [7], [6, 9]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_25

theorem s_COVER_Q3_anti_101 : FcLB (evalCNF [[1, 7], [2, 3], [6, 9], [3, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_94 s_COVER_Q3_anti_95 s_COVER_Q3_anti_96 s_COVER_Q3_anti_99 s_COVER_Q3_anti_100

theorem s_COVER_Q3_anti_102 : FcLB (evalCNF [[2, 3], [6, 9], [1, 7, 8], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_101

theorem s_COVER_Q3_anti_103 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [1, 7, 8], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_102

theorem s_COVER_Q3_anti_104 : FcLB (evalCNF [[5], [2, 3], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_94

theorem s_COVER_Q3_anti_105 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_104

theorem s_COVER_Q3_anti_106 : FcLB (evalCNF [[1], [2, 3], [5, 8], [6, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_105

theorem s_COVER_Q3_anti_107 : FcLB (evalCNF [[0], [2, 3], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_94

theorem s_COVER_Q3_anti_108 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_107

theorem s_COVER_Q3_anti_109 : FcLB (evalCNF [[8], [0, 1], [2, 3], [6, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_108

theorem s_COVER_Q3_anti_110 : FcLB (evalCNF [[8], [2, 3], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_94

theorem s_COVER_Q3_anti_111 : FcLB (evalCNF [[1], [8], [2, 3], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_110

theorem s_COVER_Q3_anti_112 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_93 s_COVER_Q3_anti_103 s_COVER_Q3_anti_106 s_COVER_Q3_anti_109 s_COVER_Q3_anti_111

theorem s_COVER_Q3_anti_113 : FcLB (evalCNF [[0, 4], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_1 s_COVER_Q3_anti_2

theorem s_COVER_Q3_anti_114 : FcLB (evalCNF [[0, 4], [6, 9], [2, 4, 6]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_115 : FcLB (evalCNF [[0], [6, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_7

theorem s_COVER_Q3_anti_116 : FcLB (evalCNF [[0, 4], [6, 9]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_115

theorem s_COVER_Q3_anti_117 : FcLB (evalCNF [[2], [0, 4], [6, 9]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_116

theorem s_COVER_Q3_anti_118 : FcLB (evalCNF [[0, 4], [2, 3], [6, 9], [2, 4, 6]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_5 s_COVER_Q3_anti_114 s_COVER_Q3_anti_13 s_COVER_Q3_anti_117 s_COVER_Q3_anti_14

theorem s_COVER_Q3_anti_119 : FcLB (evalCNF [[0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_113 s_COVER_Q3_anti_118

theorem s_COVER_Q3_anti_120 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_119

theorem s_COVER_Q3_anti_121 : FcLB (evalCNF [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_120

theorem s_COVER_Q3_anti_122 : FcLB (evalCNF [[1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_84 s_COVER_Q3_anti_101

theorem s_COVER_Q3_anti_123 : FcLB (evalCNF [[2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_122

theorem s_COVER_Q3_anti_124 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_123

theorem s_COVER_Q3_anti_125 : FcLB (evalCNF [[0, 1], [1, 8], [2, 4], [5, 8], [0, 4, 5]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_42 s_COVER_Q3_anti_43

theorem s_COVER_Q3_anti_126 : FcLB (evalCNF [[2, 4], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_127 : FcLB (evalCNF [[2], [5, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_48

theorem s_COVER_Q3_anti_128 : FcLB (evalCNF [[2, 4], [5, 8]]) 3 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_127

theorem s_COVER_Q3_anti_129 : FcLB (evalCNF [[0], [2, 4], [5, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_128

theorem s_COVER_Q3_anti_130 : FcLB (evalCNF [[0, 1], [2, 4], [5, 8], [0, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 2) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_126 s_COVER_Q3_anti_46 s_COVER_Q3_anti_129 s_COVER_Q3_anti_54 s_COVER_Q3_anti_55

theorem s_COVER_Q3_anti_131 : FcLB (evalCNF [[0, 1], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_125 s_COVER_Q3_anti_130

theorem s_COVER_Q3_anti_132 : FcLB (evalCNF [[0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_131

theorem s_COVER_Q3_anti_133 : FcLB (evalCNF [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_132

theorem s_COVER_Q3_anti_134 : FcLB (evalCNF [[0, 1], [0, 5], [3, 7], [5, 8], [1, 7, 8]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_61 s_COVER_Q3_anti_62

theorem s_COVER_Q3_anti_135 : FcLB (evalCNF [[3, 7], [5, 8], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_136 : FcLB (evalCNF [[0, 1], [5, 8], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_137 : FcLB (evalCNF [[3], [5, 8]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_48

theorem s_COVER_Q3_anti_138 : FcLB (evalCNF [[3, 7], [5, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_137

theorem s_COVER_Q3_anti_139 : FcLB (evalCNF [[1], [3, 7], [5, 8]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_138

theorem s_COVER_Q3_anti_140 : FcLB (evalCNF [[7], [0, 1], [5, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_53

theorem s_COVER_Q3_anti_141 : FcLB (evalCNF [[7], [5, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_48

theorem s_COVER_Q3_anti_142 : FcLB (evalCNF [[1], [7], [5, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_141

theorem s_COVER_Q3_anti_143 : FcLB (evalCNF [[0, 1], [3, 7], [5, 8], [1, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_135 s_COVER_Q3_anti_136 s_COVER_Q3_anti_139 s_COVER_Q3_anti_140 s_COVER_Q3_anti_142

theorem s_COVER_Q3_anti_144 : FcLB (evalCNF [[0, 1], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_anti_134 s_COVER_Q3_anti_143

theorem s_COVER_Q3_anti_145 : FcLB (evalCNF [[0, 1], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_144

theorem s_COVER_Q3_anti_146 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_145

theorem s_COVER_Q3_anti_147 : FcLB (evalCNF [[2, 3], [3, 9], [4, 5], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_3

theorem s_COVER_Q3_anti_148 : FcLB (evalCNF [[1], [2, 3], [3, 9], [4, 5], [5, 8], [6, 9], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_147

theorem s_COVER_Q3_anti_149 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_113

theorem s_COVER_Q3_anti_150 : FcLB (evalCNF [[8], [0, 1], [0, 4], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_149

theorem s_COVER_Q3_anti_151 : FcLB (evalCNF [[1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_152 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_anti_153 : FcLB (evalCNF [[1], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_2

theorem s_COVER_Q3_anti_154 : FcLB (evalCNF [[1, 8], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_153

theorem s_COVER_Q3_anti_155 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_148 s_COVER_Q3_anti_150 s_COVER_Q3_anti_151 s_COVER_Q3_anti_152 s_COVER_Q3_anti_154

theorem s_COVER_Q3_anti_156 : FcLB (evalCNF [[2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_15

theorem s_COVER_Q3_anti_157 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_156

theorem s_COVER_Q3_anti_158 : FcLB (evalCNF [[1], [2, 3], [4, 5], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_15

theorem s_COVER_Q3_anti_159 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_158

theorem s_COVER_Q3_anti_160 : FcLB (evalCNF [[5], [2, 3], [6, 9], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_5

theorem s_COVER_Q3_anti_161 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_160

theorem s_COVER_Q3_anti_162 : FcLB (evalCNF [[0], [2, 3], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_161

theorem s_COVER_Q3_anti_163 : FcLB (evalCNF [[0], [2, 3], [6, 9], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_5

theorem s_COVER_Q3_anti_164 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_163

theorem s_COVER_Q3_anti_165 : FcLB (evalCNF [[5], [0, 1], [2, 3], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_164

theorem s_COVER_Q3_anti_166 : FcLB (evalCNF [[0], [5], [2, 3], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_160

theorem s_COVER_Q3_anti_167 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_anti_157 s_COVER_Q3_anti_159 s_COVER_Q3_anti_162 s_COVER_Q3_anti_165 s_COVER_Q3_anti_166

theorem s_COVER_Q3_anti_168 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_122

theorem s_COVER_Q3_anti_169 : FcLB (evalCNF [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_168

theorem s_COVER_Q3_anti_170 : FcLB (evalCNF [[1], [2, 3], [4, 5], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_16

theorem s_COVER_Q3_anti_171 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_170

theorem s_COVER_Q3_anti_172 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 0 false = [[1], [2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 0 true = [[2, 3], [5, 8], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 1 false = [[0], [2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 1 true = [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 2 false = [[3], [0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 2 true = [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 3 false = [[2], [0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 3 true = [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 4 false = [[0, 1], [0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 4 true = [[0, 1], [2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 5 false = [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_5 : isNormCNF [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 5 true = [[0, 1], [2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 6 false = [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 6 true = [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 7 false = [[0, 1], [1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 7 true = [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 8 false = [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_8 : isNormCNF [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 8 true = [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 9 false = [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 9 true = [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_18) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_38)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_39) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_40)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_59) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_79)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_80) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_81)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_91) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_121) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_124)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_133) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_133) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_146) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_133) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_133) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_146) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_146)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_133) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_133) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_146) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_146)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_155) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_155) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_167) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_167)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_155) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_155) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_167) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_167)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_169) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_169) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_171) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_anti_171)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem cert_COVER_Q3_anti : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 14 :=
  s_COVER_Q3_anti_172

end FcKernel.Certs
