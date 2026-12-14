import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_COVER_M8_0 : FcLB (evalCNF [[1, 10], [5, 9], [5, 10], [0, 1, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_1 : FcLB (evalCNF [[1, 9], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_2 : FcLB (evalCNF [[5, 9], [5, 10], [0, 1, 9]]) 5 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1

theorem s_COVER_M8_3 : FcLB (evalCNF [[5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_0 s_COVER_M8_2

theorem s_COVER_M8_4 : FcLB (evalCNF [[7], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3

theorem s_COVER_M8_5 : FcLB (evalCNF [[1, 9], [5, 9], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_6 : FcLB (evalCNF [[1, 10], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_7 : FcLB (evalCNF [[5, 9], [5, 10], [1, 2, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_6

theorem s_COVER_M8_8 : FcLB (evalCNF [[5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_5 s_COVER_M8_7

theorem s_COVER_M8_9 : FcLB (evalCNF [[0, 7], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_8

theorem s_COVER_M8_10 : FcLB (evalCNF [[0, 7], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_4 s_COVER_M8_9

theorem s_COVER_M8_11 : FcLB (evalCNF [[5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_10

theorem s_COVER_M8_12 : FcLB (evalCNF [[2, 10], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_13 : FcLB (evalCNF [[3, 8], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_14 : FcLB (evalCNF [[2]]) 0 :=
  cnf_triv [[2]]

theorem s_COVER_M8_15 : FcLB (evalCNF [[2, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_14

theorem s_COVER_M8_16 : FcLB (evalCNF [[11], [2, 10]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_15

theorem s_COVER_M8_17 : FcLB (evalCNF [[2, 10], [7, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_16

theorem s_COVER_M8_18 : FcLB (evalCNF [[3], [2, 10], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_17

theorem s_COVER_M8_19 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_COVER_M8_20 : FcLB (evalCNF [[3, 8]]) 1 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_19

theorem s_COVER_M8_21 : FcLB (evalCNF [[11], [3, 8]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_20

theorem s_COVER_M8_22 : FcLB (evalCNF [[3, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_21

theorem s_COVER_M8_23 : FcLB (evalCNF [[2], [3, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_22

theorem s_COVER_M8_24 : FcLB (evalCNF [[11]]) 0 :=
  cnf_triv [[11]]

theorem s_COVER_M8_25 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_24

theorem s_COVER_M8_26 : FcLB (evalCNF [[2], [7, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_25

theorem s_COVER_M8_27 : FcLB (evalCNF [[2], [3], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_26

theorem s_COVER_M8_28 : FcLB (evalCNF [[2, 10], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_12 s_COVER_M8_13 s_COVER_M8_18 s_COVER_M8_23 s_COVER_M8_27

theorem s_COVER_M8_29 : FcLB (evalCNF [[5], [2, 10], [3, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_28

theorem s_COVER_M8_30 : FcLB (evalCNF [[2, 10], [3, 8], [5, 10], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_28

theorem s_COVER_M8_31 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [2, 3, 11]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_29 s_COVER_M8_30

theorem s_COVER_M8_32 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_31

theorem s_COVER_M8_33 : FcLB (evalCNF [[3, 8], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_34 : FcLB (evalCNF [[2], [3, 8], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_33

theorem s_COVER_M8_35 : FcLB (evalCNF [[3, 8], [7, 8], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_36 : FcLB (evalCNF [[1, 2], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_34 s_COVER_M8_35

theorem s_COVER_M8_37 : FcLB (evalCNF [[1, 2], [3, 8], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_38 : FcLB (evalCNF [[3, 8], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_39 : FcLB (evalCNF [[1, 2]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_14

theorem s_COVER_M8_40 : FcLB (evalCNF [[3], [1, 2]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_39

theorem s_COVER_M8_41 : FcLB (evalCNF [[1, 2], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_40

theorem s_COVER_M8_42 : FcLB (evalCNF [[11], [1, 2], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_41

theorem s_COVER_M8_43 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_M8_44 : FcLB (evalCNF [[7, 11]]) 1 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_43

theorem s_COVER_M8_45 : FcLB (evalCNF [[3], [7, 11]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_44

theorem s_COVER_M8_46 : FcLB (evalCNF [[3, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_45

theorem s_COVER_M8_47 : FcLB (evalCNF [[2], [3, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_46

theorem s_COVER_M8_48 : FcLB (evalCNF [[3]]) 0 :=
  cnf_triv [[3]]

theorem s_COVER_M8_49 : FcLB (evalCNF [[3, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_48

theorem s_COVER_M8_50 : FcLB (evalCNF [[2], [3, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_49

theorem s_COVER_M8_51 : FcLB (evalCNF [[2], [11], [3, 8]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_50

theorem s_COVER_M8_52 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_37 s_COVER_M8_38 s_COVER_M8_42 s_COVER_M8_47 s_COVER_M8_51

theorem s_COVER_M8_53 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_36 s_COVER_M8_52

theorem s_COVER_M8_54 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_53

theorem s_COVER_M8_55 : FcLB (evalCNF [[3, 8], [5, 10], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_54

theorem s_COVER_M8_56 : FcLB (evalCNF [[0, 9], [3, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_57 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_58 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_COVER_M8_59 : FcLB (evalCNF [[0, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_58

theorem s_COVER_M8_60 : FcLB (evalCNF [[8], [0, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_59

theorem s_COVER_M8_61 : FcLB (evalCNF [[0, 9], [3, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_60

theorem s_COVER_M8_62 : FcLB (evalCNF [[7], [0, 9], [3, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_61

theorem s_COVER_M8_63 : FcLB (evalCNF [[8], [7, 11]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_25

theorem s_COVER_M8_64 : FcLB (evalCNF [[3, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_63

theorem s_COVER_M8_65 : FcLB (evalCNF [[0], [3, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_64

theorem s_COVER_M8_66 : FcLB (evalCNF [[0], [3, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_20

theorem s_COVER_M8_67 : FcLB (evalCNF [[0], [7], [3, 8]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_66

theorem s_COVER_M8_68 : FcLB (evalCNF [[0, 9], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_56 s_COVER_M8_57 s_COVER_M8_62 s_COVER_M8_65 s_COVER_M8_67

theorem s_COVER_M8_69 : FcLB (evalCNF [[5], [0, 9], [3, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_68

theorem s_COVER_M8_70 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_68

theorem s_COVER_M8_71 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_69 s_COVER_M8_70

theorem s_COVER_M8_72 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_71

theorem s_COVER_M8_73 : FcLB (evalCNF [[3, 8], [3, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_74 : FcLB (evalCNF [[0], [3, 8], [3, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_73

theorem s_COVER_M8_75 : FcLB (evalCNF [[3, 8], [3, 11], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_76 : FcLB (evalCNF [[0, 1], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_74 s_COVER_M8_75

theorem s_COVER_M8_77 : FcLB (evalCNF [[0, 1], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_78 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_79 : FcLB (evalCNF [[0, 1]]) 1 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_58

theorem s_COVER_M8_80 : FcLB (evalCNF [[7], [0, 1]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_79

theorem s_COVER_M8_81 : FcLB (evalCNF [[0, 1], [7, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_80

theorem s_COVER_M8_82 : FcLB (evalCNF [[8], [0, 1], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_81

theorem s_COVER_M8_83 : FcLB (evalCNF [[7], [3, 8]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_49

theorem s_COVER_M8_84 : FcLB (evalCNF [[3, 8], [7, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_83

theorem s_COVER_M8_85 : FcLB (evalCNF [[0], [3, 8], [7, 11]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_84

theorem s_COVER_M8_86 : FcLB (evalCNF [[0], [7, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_44

theorem s_COVER_M8_87 : FcLB (evalCNF [[0], [8], [7, 11]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_86

theorem s_COVER_M8_88 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 1) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_77 s_COVER_M8_78 s_COVER_M8_82 s_COVER_M8_85 s_COVER_M8_87

theorem s_COVER_M8_89 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_76 s_COVER_M8_88

theorem s_COVER_M8_90 : FcLB (evalCNF [[3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_89

theorem s_COVER_M8_91 : FcLB (evalCNF [[3, 8], [5, 9], [7, 11], [0, 1, 9], [0, 7, 8], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_90

theorem s_COVER_M8_92 : FcLB (evalCNF [[11], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_8

theorem s_COVER_M8_93 : FcLB (evalCNF [[2, 11], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3

theorem s_COVER_M8_94 : FcLB (evalCNF [[2, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_92 s_COVER_M8_93

theorem s_COVER_M8_95 : FcLB (evalCNF [[5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_94

theorem s_COVER_M8_96 : FcLB (evalCNF [[3], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_8

theorem s_COVER_M8_97 : FcLB (evalCNF [[2, 3], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3

theorem s_COVER_M8_98 : FcLB (evalCNF [[2, 3], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_96 s_COVER_M8_97

theorem s_COVER_M8_99 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_98

theorem s_COVER_M8_100 : FcLB (evalCNF [[8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_3

theorem s_COVER_M8_101 : FcLB (evalCNF [[0, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_8

theorem s_COVER_M8_102 : FcLB (evalCNF [[0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_100 s_COVER_M8_101

theorem s_COVER_M8_103 : FcLB (evalCNF [[3, 8], [5, 9], [5, 10], [0, 1, 9], [0, 7, 8], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_102

theorem s_COVER_M8_104 : FcLB (evalCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_105 : FcLB (evalCNF [[3, 8], [3, 11], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_106 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_105 s_COVER_M8_78

theorem s_COVER_M8_107 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_108 : FcLB (evalCNF [[0, 1], [1, 2], [7, 11], [2, 3, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_109 : FcLB (evalCNF [[0, 1], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_110 : FcLB (evalCNF [[0, 1], [3, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_111 : FcLB (evalCNF [[0, 1], [7, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_86

theorem s_COVER_M8_112 : FcLB (evalCNF [[8], [0, 1], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_111

theorem s_COVER_M8_113 : FcLB (evalCNF [[0], [3, 8]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_49

theorem s_COVER_M8_114 : FcLB (evalCNF [[0, 1], [3, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_113

theorem s_COVER_M8_115 : FcLB (evalCNF [[7], [0, 1], [3, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_114

theorem s_COVER_M8_116 : FcLB (evalCNF [[7], [8], [0, 1]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_80

theorem s_COVER_M8_117 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_109 s_COVER_M8_110 s_COVER_M8_112 s_COVER_M8_115 s_COVER_M8_116

theorem s_COVER_M8_118 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [2, 3, 11]]) 6 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_119 : FcLB (evalCNF [[0, 1], [1, 2], [2, 3], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_120 : FcLB (evalCNF [[7], [0, 1], [1, 2], [2, 3], [3, 8]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_119

theorem s_COVER_M8_121 : FcLB (evalCNF [[0, 1], [1, 2], [2, 11], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_122 : FcLB (evalCNF [[8], [0, 1], [1, 2], [2, 11], [7, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_121

theorem s_COVER_M8_123 : FcLB (evalCNF [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_75

theorem s_COVER_M8_124 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_125 : FcLB (evalCNF [[11], [0, 1], [0, 8], [1, 2], [3, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_124

theorem s_COVER_M8_126 : FcLB (evalCNF [[0, 1], [0, 7], [1, 2], [7, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_127 : FcLB (evalCNF [[3], [0, 1], [0, 7], [1, 2], [7, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_126

theorem s_COVER_M8_128 : FcLB (evalCNF [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_35

theorem s_COVER_M8_129 : FcLB (evalCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  have hn : isNormCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 0 false = [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3, 8], [7, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 0 true = [[1, 2], [3, 8], [7, 11], [2, 3, 11]] := rfl
  have hn1_0 : isNormCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 1 false = [[0], [2], [3, 8], [7, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2], [3, 8], [7, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 1 true = [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_1 : isNormCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 2 false = [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[1], [3, 8], [3, 11], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 2 true = [[0, 1], [3, 8], [7, 11], [0, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 3 false = [[8], [0, 1], [1, 2], [2, 11], [7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 1], [1, 2], [2, 11], [7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 3 true = [[0, 1], [1, 2], [7, 11], [0, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 2], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 7 false = [[11], [0, 1], [0, 8], [1, 2], [3, 8]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 1], [0, 8], [1, 2], [3, 8]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 7 true = [[0, 1], [1, 2], [3, 8], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [1, 2], [3, 8], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 8 false = [[3], [0, 1], [0, 7], [1, 2], [7, 11]] := rfl
  have hr1_8 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 8 true = [[0, 1], [1, 2], [7, 11], [2, 3, 11]] := rfl
  have hr0_11 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 11 false = [[7], [0, 1], [1, 2], [2, 3], [3, 8]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 1], [1, 2], [2, 3], [3, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [1, 2], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] 11 true = [[0, 1], [1, 2], [3, 8], [0, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [1, 2], [3, 8], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 7, 8, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_128) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_106) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_M8_52) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_M8_106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_123) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_117) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_123) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_117)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_125) (fg_km2_d2 hn hn0_0 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_0 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_125) (fg_km2_d2 hn hn1_0 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_123) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_117) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_106) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_106) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_125) (fg_km2_d2 hn hn0_1 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_106) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_106)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_106) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_106)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km2_d2 hn hn1_2 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_125) (fg_km2_d2 hn hn0_2 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118) (fg_km2_d2 hn hn1_2 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_125) (fg_km2_d2 hn hn1_2 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_118)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_122) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_104) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_104)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn0_7 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_120) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_107)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_127) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_108) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_108)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_130 : FcLB (evalCNF [[0, 1], [3, 8], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_129 s_COVER_M8_89

theorem s_COVER_M8_131 : FcLB (evalCNF [[3, 8], [7, 11], [0, 1, 9], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_130

theorem s_COVER_M8_132 : FcLB (evalCNF [[8], [2, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_94

theorem s_COVER_M8_133 : FcLB (evalCNF [[3, 8], [7, 8], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_134 : FcLB (evalCNF [[2], [3, 8], [7, 8], [7, 11]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_133

theorem s_COVER_M8_135 : FcLB (evalCNF [[3, 8], [7, 8], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_136 : FcLB (evalCNF [[2, 10], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_134 s_COVER_M8_135

theorem s_COVER_M8_137 : FcLB (evalCNF [[2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_136 s_COVER_M8_28

theorem s_COVER_M8_138 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_137

theorem s_COVER_M8_139 : FcLB (evalCNF [[0, 9], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_140 : FcLB (evalCNF [[7], [0, 9], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_139

theorem s_COVER_M8_141 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_142 : FcLB (evalCNF [[0, 7], [0, 9], [5, 9], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_140 s_COVER_M8_141

theorem s_COVER_M8_143 : FcLB (evalCNF [[0, 9], [5, 9], [5, 10], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_142

theorem s_COVER_M8_144 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_143

theorem s_COVER_M8_145 : FcLB (evalCNF [[0, 9], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_74 s_COVER_M8_75

theorem s_COVER_M8_146 : FcLB (evalCNF [[0, 9], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_147 : FcLB (evalCNF [[7], [0, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_59

theorem s_COVER_M8_148 : FcLB (evalCNF [[0, 9], [7, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_147

theorem s_COVER_M8_149 : FcLB (evalCNF [[8], [0, 9], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_148

theorem s_COVER_M8_150 : FcLB (evalCNF [[0, 9], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 9) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_146 s_COVER_M8_78 s_COVER_M8_149 s_COVER_M8_85 s_COVER_M8_87

theorem s_COVER_M8_151 : FcLB (evalCNF [[0, 9], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_145 s_COVER_M8_150

theorem s_COVER_M8_152 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_151

theorem s_COVER_M8_153 : FcLB (evalCNF [[2, 10], [3, 8], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_137

theorem s_COVER_M8_154 : FcLB (evalCNF [[2, 10], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_155 : FcLB (evalCNF [[11], [2, 10], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_154

theorem s_COVER_M8_156 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_157 : FcLB (evalCNF [[2, 10], [2, 11], [5, 9], [5, 10], [7, 11]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_155 s_COVER_M8_156

theorem s_COVER_M8_158 : FcLB (evalCNF [[2, 10], [5, 9], [5, 10], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_157

theorem s_COVER_M8_159 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_158

theorem s_COVER_M8_160 : FcLB (evalCNF [[5], [0, 9], [3, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_150

theorem s_COVER_M8_161 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_150

theorem s_COVER_M8_162 : FcLB (evalCNF [[0, 9], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_160 s_COVER_M8_161

theorem s_COVER_M8_163 : FcLB (evalCNF [[3], [2, 10], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_154

theorem s_COVER_M8_164 : FcLB (evalCNF [[2, 3], [2, 10], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_165 : FcLB (evalCNF [[2, 3], [2, 10], [3, 8], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_163 s_COVER_M8_164

theorem s_COVER_M8_166 : FcLB (evalCNF [[2, 10], [3, 8], [5, 9], [5, 10], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_165

theorem s_COVER_M8_167 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_166

theorem s_COVER_M8_168 : FcLB (evalCNF [[2, 10], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_169 : FcLB (evalCNF [[0], [2, 10], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_168

theorem s_COVER_M8_170 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_171 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_169 s_COVER_M8_170

theorem s_COVER_M8_172 : FcLB (evalCNF [[0, 7], [0, 9], [2, 10], [5, 9], [5, 10], [7, 11]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_171

theorem s_COVER_M8_173 : FcLB (evalCNF [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 10], [7, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_172

theorem s_COVER_M8_174 : FcLB (evalCNF [[0, 9], [3, 8], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_175 : FcLB (evalCNF [[0, 9], [7, 11], [0, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_176 : FcLB (evalCNF [[0, 9], [3, 8]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_66

theorem s_COVER_M8_177 : FcLB (evalCNF [[7], [0, 9], [3, 8]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_176

theorem s_COVER_M8_178 : FcLB (evalCNF [[0], [7, 11]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_25

theorem s_COVER_M8_179 : FcLB (evalCNF [[0, 9], [7, 11]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_178

theorem s_COVER_M8_180 : FcLB (evalCNF [[8], [0, 9], [7, 11]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_179

theorem s_COVER_M8_181 : FcLB (evalCNF [[7], [8], [0, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_60

theorem s_COVER_M8_182 : FcLB (evalCNF [[0, 9], [3, 8], [7, 11], [0, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 3) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_174 s_COVER_M8_175 s_COVER_M8_177 s_COVER_M8_180 s_COVER_M8_181

theorem s_COVER_M8_183 : FcLB (evalCNF [[2], [0, 9], [3, 8], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_182

theorem s_COVER_M8_184 : FcLB (evalCNF [[2], [5], [0, 9], [3, 8], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_183

theorem s_COVER_M8_185 : FcLB (evalCNF [[3, 8], [3, 11], [7, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_186 : FcLB (evalCNF [[0], [3, 8], [3, 11], [7, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_185

theorem s_COVER_M8_187 : FcLB (evalCNF [[0, 9], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_186 s_COVER_M8_105

theorem s_COVER_M8_188 : FcLB (evalCNF [[0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_187

theorem s_COVER_M8_189 : FcLB (evalCNF [[10], [0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_188

theorem s_COVER_M8_190 : FcLB (evalCNF [[0, 9], [5, 9], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_191 : FcLB (evalCNF [[2], [0, 9], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_190

theorem s_COVER_M8_192 : FcLB (evalCNF [[0, 9], [2, 10], [5, 9], [5, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_193 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_191 s_COVER_M8_192

theorem s_COVER_M8_194 : FcLB (evalCNF [[0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_193

theorem s_COVER_M8_195 : FcLB (evalCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_194

theorem s_COVER_M8_196 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [5, 9], [5, 10]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_169 s_COVER_M8_170

theorem s_COVER_M8_197 : FcLB (evalCNF [[0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_196

theorem s_COVER_M8_198 : FcLB (evalCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_197

theorem s_COVER_M8_199 : FcLB (evalCNF [[2, 10], [3, 8], [7, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_34 s_COVER_M8_35

theorem s_COVER_M8_200 : FcLB (evalCNF [[2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_199

theorem s_COVER_M8_201 : FcLB (evalCNF [[9], [2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_200

theorem s_COVER_M8_202 : FcLB (evalCNF [[2, 10], [3, 8], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_203 : FcLB (evalCNF [[3], [2, 10]]) 2 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_15

theorem s_COVER_M8_204 : FcLB (evalCNF [[2, 10], [3, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_203

theorem s_COVER_M8_205 : FcLB (evalCNF [[11], [2, 10], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_204

theorem s_COVER_M8_206 : FcLB (evalCNF [[2, 10], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_202 s_COVER_M8_38 s_COVER_M8_205 s_COVER_M8_47 s_COVER_M8_51

theorem s_COVER_M8_207 : FcLB (evalCNF [[0], [2, 10], [3, 8], [7, 11], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_206

theorem s_COVER_M8_208 : FcLB (evalCNF [[0], [5], [2, 10], [3, 8], [7, 11], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_207

theorem s_COVER_M8_209 : FcLB (evalCNF [[3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_135 s_COVER_M8_38

theorem s_COVER_M8_210 : FcLB (evalCNF [[10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_209

theorem s_COVER_M8_211 : FcLB (evalCNF [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_210

set_option maxHeartbeats 4000000 in
theorem s_COVER_M8_212 : FcLB (evalCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]]) 12 :=
  have hn : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 0 false = [[9], [2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]] := rfl
  have hn0_0 : isNormCNF [[9], [2, 10], [3, 8], [5, 10], [7, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 0 true = [[2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [2, 3, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 2 false = [[10], [0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[10], [0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 2 true = [[0, 9], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 9], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 3 false = [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] := rfl
  have hn0_3 : isNormCNF [[8], [0, 9], [2, 10], [2, 11], [5, 9], [5, 10], [7, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 3 true = [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [0, 7, 8]] := rfl
  have hn1_3 : isNormCNF [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [0, 7, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 5 false = [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn0_5 : isNormCNF [[9], [10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 5 true = [[0, 9], [2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 9], [2, 10], [3, 8], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_7 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 7 false = [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_7 : isNormCNF [[11], [0, 8], [0, 9], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 7 true = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [2, 3, 11]] := rfl
  have hn1_7 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [2, 3, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 8 false = [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 10], [7, 11]] := rfl
  have hn0_8 : isNormCNF [[3], [0, 7], [0, 9], [2, 10], [5, 9], [5, 10], [7, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 8 true = [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [2, 3, 11]] := rfl
  have hn1_8 : isNormCNF [[0, 9], [2, 10], [5, 9], [5, 10], [7, 11], [2, 3, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 9 false = [[0], [5], [2, 10], [3, 8], [7, 11], [2, 3, 11]] := rfl
  have hn0_9 : isNormCNF [[0], [5], [2, 10], [3, 8], [7, 11], [2, 3, 11]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 9 true = [[2, 10], [3, 8], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 10], [3, 8], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 10 false = [[2], [5], [0, 9], [3, 8], [7, 11], [0, 7, 8]] := rfl
  have hr1_10 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 10 true = [[0, 9], [3, 8], [5, 9], [7, 11], [0, 7, 8], [2, 3, 11]] := rfl
  have hr0_11 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 11 false = [[7], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [5, 10]] := rfl
  have hn0_11 : isNormCNF [[7], [0, 9], [2, 3], [2, 10], [3, 8], [5, 9], [5, 10]] = true := rfl
  have hr1_11 : restrictCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [7, 11], [0, 7, 8], [2, 3, 11]] 11 true = [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [0, 7, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 9], [2, 10], [3, 8], [5, 9], [5, 10], [0, 7, 8]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 7, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_162) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_M8_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_144) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_201) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_201) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_31) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_31)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_159) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_159)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_153) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_201) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_201) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_31) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_31)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_M8_162) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_M8_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km2_d2 hn hn0_2 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km2_d2 hn hn1_2 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_162) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_162) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_162) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_189) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_162) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_162)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_144) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_144)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_159) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_159)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_153) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_195) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_144) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_144)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_211) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_138) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_138)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km2_d2 hn hn0_7 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_159) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km2_d2 hn hn1_7 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_M8_159)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km2_d2 hn hn0_7 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_153) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km2_d2 hn hn1_7 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_153)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_7 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_7 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_198) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_167) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_167)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_M8_159) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_M8_159)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_173) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_159) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_159)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_208) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_153) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_153)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_184) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_M8_152) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_M8_152)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_M8_213 : FcLB (evalCNF [[5], [0, 1], [3, 8], [7, 11], [0, 7, 8], [1, 2, 10], [2, 3, 11]]) 12 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_130

theorem s_COVER_M8_214 : FcLB (evalCNF [[7], [2, 3], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_98

theorem s_COVER_M8_215 : FcLB (evalCNF [[11], [0, 8], [3, 8], [5, 9], [5, 10], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_102

theorem s_COVER_M8_216 : FcLB (evalCNF [[3], [0, 7], [5, 9], [5, 10], [7, 11], [0, 1, 9], [1, 2, 10]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_10

theorem s_COVER_M8_217 : FcLB (evalCNF [[0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_145

theorem s_COVER_M8_218 : FcLB (evalCNF [[10], [0, 9], [3, 8], [3, 11], [5, 9], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_217

theorem s_COVER_M8_219 : FcLB (evalCNF [[0, 1], [1, 10], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_76

theorem s_COVER_M8_220 : FcLB (evalCNF [[5], [0, 1], [1, 10], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_219

theorem s_COVER_M8_221 : FcLB (evalCNF [[3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 7, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_222 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 10], [7, 11], [0, 7, 8]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_223 : FcLB (evalCNF [[10], [3, 8], [3, 11], [7, 11], [0, 7, 8]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_105

theorem s_COVER_M8_224 : FcLB (evalCNF [[3, 8], [3, 11], [5, 10], [7, 11], [0, 7, 8]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_223

theorem s_COVER_M8_225 : FcLB (evalCNF [[1, 10], [3, 8], [3, 11], [5, 9], [5, 10], [7, 11], [0, 1, 9], [0, 7, 8]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 9) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_218 s_COVER_M8_220 s_COVER_M8_221 s_COVER_M8_222 s_COVER_M8_224

theorem s_COVER_M8_226 : FcLB (evalCNF [[2], [1, 9], [5, 9], [5, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_1

theorem s_COVER_M8_227 : FcLB (evalCNF [[1, 9], [5, 9], [5, 10], [1, 2, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_228 : FcLB (evalCNF [[1, 9], [2, 3], [5, 9], [5, 10], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_226 s_COVER_M8_227

theorem s_COVER_M8_229 : FcLB (evalCNF [[1, 9], [2, 3], [3, 8], [5, 9], [5, 10], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_228

theorem s_COVER_M8_230 : FcLB (evalCNF [[7], [1, 9], [2, 3], [3, 8], [5, 9], [5, 10], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_229

theorem s_COVER_M8_231 : FcLB (evalCNF [[1, 9], [2, 11], [5, 9], [5, 10], [1, 2, 10]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_M8_226 s_COVER_M8_227

theorem s_COVER_M8_232 : FcLB (evalCNF [[1, 9], [2, 11], [5, 9], [5, 10], [7, 11], [1, 2, 10]]) 8 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_231

theorem s_COVER_M8_233 : FcLB (evalCNF [[8], [1, 9], [2, 11], [5, 9], [5, 10], [7, 11], [1, 2, 10]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_232

theorem s_COVER_M8_234 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [1, 2, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_235 : FcLB (evalCNF [[1, 9], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_236 : FcLB (evalCNF [[7], [1, 9], [5, 9], [5, 10], [1, 2, 10]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_5

theorem s_COVER_M8_237 : FcLB (evalCNF [[1, 9], [5, 9], [5, 10], [7, 8], [1, 2, 10]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_236

theorem s_COVER_M8_238 : FcLB (evalCNF [[1, 9], [3, 8], [5, 9], [5, 10], [7, 8], [7, 11], [1, 2, 10], [2, 3, 11]]) 11 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 3) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_230 s_COVER_M8_233 s_COVER_M8_234 s_COVER_M8_235 s_COVER_M8_237

theorem s_COVER_M8_239 : FcLB (evalCNF [[1, 2], [3, 8], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_240 : FcLB (evalCNF [[1, 2], [7, 11], [2, 3, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_241 : FcLB (evalCNF [[1, 2], [3, 8]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_50

theorem s_COVER_M8_242 : FcLB (evalCNF [[11], [1, 2], [3, 8]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_241

theorem s_COVER_M8_243 : FcLB (evalCNF [[2], [7, 11]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_44

theorem s_COVER_M8_244 : FcLB (evalCNF [[1, 2], [7, 11]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_243

theorem s_COVER_M8_245 : FcLB (evalCNF [[3], [1, 2], [7, 11]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_244

theorem s_COVER_M8_246 : FcLB (evalCNF [[3], [11], [1, 2]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_40

theorem s_COVER_M8_247 : FcLB (evalCNF [[1, 2], [3, 8], [7, 11], [2, 3, 11]]) 7 :=
  cnf_f1_pair_cc (v1 := 7) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_M8_239 s_COVER_M8_240 s_COVER_M8_242 s_COVER_M8_245 s_COVER_M8_246

theorem s_COVER_M8_248 : FcLB (evalCNF [[0, 1], [0, 8], [1, 2], [3, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_M8_249 : FcLB (evalCNF [[11], [0, 1], [0, 8], [1, 2], [3, 8]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_M8_248

end FcKernel.Certs
