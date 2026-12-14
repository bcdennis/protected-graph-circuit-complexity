import FcKernel.CertHelpers

namespace FcKernel.Certs

theorem s_K23_minus_e_p_0 : FcLB (evalCNF [[5, 8], [6, 9], [8, 9]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K23_minus_e_p_1 : FcLB (evalCNF [[7], [5, 8], [6, 9], [8, 9]]) 5 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_0

theorem s_K23_minus_e_p_2 : FcLB (evalCNF [[5, 8], [6, 9], [8, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K23_minus_e_p_3 : FcLB (evalCNF [[4, 7], [5, 8], [6, 9], [8, 9], [5, 6, 7]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K23_minus_e_p_1 s_K23_minus_e_p_2

theorem s_K23_minus_e_p_4 : FcLB (evalCNF [[5, 8], [6, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K23_minus_e_p_5 : FcLB (evalCNF [[4, 7], [6, 9], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K23_minus_e_p_6 : FcLB (evalCNF [[6]]) 0 :=
  cnf_triv [[6]]

theorem s_K23_minus_e_p_7 : FcLB (evalCNF [[6, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_6

theorem s_K23_minus_e_p_8 : FcLB (evalCNF [[5], [6, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_7

theorem s_K23_minus_e_p_9 : FcLB (evalCNF [[5, 8], [6, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_8

theorem s_K23_minus_e_p_10 : FcLB (evalCNF [[7], [5, 8], [6, 9]]) 4 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_9

theorem s_K23_minus_e_p_11 : FcLB (evalCNF [[4], [6, 9]]) 2 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_7

theorem s_K23_minus_e_p_12 : FcLB (evalCNF [[4, 7], [6, 9]]) 3 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_11

theorem s_K23_minus_e_p_13 : FcLB (evalCNF [[5], [4, 7], [6, 9]]) 4 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_12

theorem s_K23_minus_e_p_14 : FcLB (evalCNF [[7], [6, 9]]) 2 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_7

theorem s_K23_minus_e_p_15 : FcLB (evalCNF [[5], [7], [6, 9]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_14

theorem s_K23_minus_e_p_16 : FcLB (evalCNF [[4, 7], [5, 8], [6, 9], [5, 6, 7]]) 7 :=
  cnf_f1_pair_cc (v1 := 4) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K23_minus_e_p_4 s_K23_minus_e_p_5 s_K23_minus_e_p_10 s_K23_minus_e_p_13 s_K23_minus_e_p_15

theorem s_K23_minus_e_p_17 : FcLB (evalCNF [[4, 7], [5, 8], [6, 9], [1, 8, 9], [5, 6, 7]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K23_minus_e_p_3 s_K23_minus_e_p_16

theorem s_K23_minus_e_p_18 : FcLB (evalCNF [[4, 7], [5, 8], [1, 8, 9], [3, 6, 9], [5, 6, 7]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_17

theorem s_K23_minus_e_p_19 : FcLB (evalCNF [[4, 7], [1, 8, 9], [2, 5, 8], [3, 6, 9], [5, 6, 7]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_18

theorem s_K23_minus_e_p_20 : FcLB (evalCNF [[4, 7], [1, 8, 9], [2, 5, 8], [3, 6, 9], [0, 5, 6, 7]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K23_minus_e_p_19

theorem cert_K23_minus_e_p : FcLB (evalCNF [[4, 7], [1, 8, 9], [2, 5, 8], [3, 6, 9], [0, 5, 6, 7]]) 12 :=
  s_K23_minus_e_p_20

end FcKernel.Certs
