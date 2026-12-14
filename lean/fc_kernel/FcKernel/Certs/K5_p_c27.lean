import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c9
import FcKernel.Certs.K5_p_c10
import FcKernel.Certs.K5_p_c13
import FcKernel.Certs.K5_p_c14
import FcKernel.Certs.K5_p_c15
import FcKernel.Certs.K5_p_c24
import FcKernel.Certs.K5_p_c25
import FcKernel.Certs.K5_p_c26

namespace FcKernel.Certs

theorem s_K5_p_6750 : FcLB (evalCNF [[5], [2, 13], [10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6749

theorem s_K5_p_6751 : FcLB (evalCNF [[2, 13], [10, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1383

theorem s_K5_p_6752 : FcLB (evalCNF [[2, 13], [5, 8], [8, 11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6753 : FcLB (evalCNF [[2, 13], [5, 8], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6752

theorem s_K5_p_6754 : FcLB (evalCNF [[10], [2, 13], [5, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6752

theorem s_K5_p_6755 : FcLB (evalCNF [[2], [5, 10], [10, 14]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6019

theorem s_K5_p_6756 : FcLB (evalCNF [[2, 13], [5, 10], [10, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6755

theorem s_K5_p_6757 : FcLB (evalCNF [[2, 13], [10, 14], [5, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6756

theorem s_K5_p_6758 : FcLB (evalCNF [[2], [5, 8], [5, 11]]) 3 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6021

theorem s_K5_p_6759 : FcLB (evalCNF [[2, 13], [5, 8], [5, 11]]) 4 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6758

theorem s_K5_p_6760 : FcLB (evalCNF [[14], [2, 13], [5, 8], [5, 11]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6759

theorem s_K5_p_6761 : FcLB (evalCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 2 false = [[13], [5, 8], [10, 14], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[13], [5, 8], [10, 14], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 2 true = [[5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hr0_5 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 5 false = [[8], [2, 13], [10, 11], [10, 14]] := rfl
  have hn0_5 : isNormCNF [[8], [2, 13], [10, 11], [10, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 5 true = [[2, 13], [10, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 8 false = [[5], [2, 13], [10, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [2, 13], [10, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 8 true = [[2, 13], [10, 14], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [10, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 10 false = [[14], [2, 13], [5, 8], [5, 11]] := rfl
  have hn0_10 : isNormCNF [[14], [2, 13], [5, 8], [5, 11]] = true := rfl
  have hr1_10 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 10 true = [[2, 13], [5, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [5, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 11 false = [[2, 13], [5, 8], [5, 10], [10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[2, 13], [5, 8], [5, 10], [10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 11 true = [[2, 13], [5, 8], [10, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [5, 8], [10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 13 false = [[2], [5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [5, 8], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 13 true = [[5, 8], [10, 14], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [10, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 14 false = [[10], [2, 13], [5, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [2, 13], [5, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [5, 8], [10, 14], [5, 10, 11], [8, 11, 13, 14]] 14 true = [[2, 13], [5, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [5, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [2, 5, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6092) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6092) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6092) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6092) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6092) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6092)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_506) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6092) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6092)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km5 hn hn1_8 hr0_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_2441 rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6751)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_2441 rfl (le_of_ble rfl) s_K5_p_6751) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6753) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6751)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6751)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6751)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6754) (fg_km5 hn hn1_14 hr0_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_2441 rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6751) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6751)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km5 hn hn0_10 hr1_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6757 rfl (le_of_ble rfl) s_K5_p_6750) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6753)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km4 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6750) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6754) (fg_km5 hn hn1_14 hr1_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6757 rfl (le_of_ble rfl) s_K5_p_6750)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6753) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6753)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km4 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6753) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6753)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6754) (fg_km5 hn hn1_14 hr0_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6760 rfl (le_of_ble rfl) s_K5_p_6753) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6753) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6753)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6726)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6726) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6754) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6726)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6748) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6754) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6748)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6762 : FcLB (evalCNF [[2, 13], [10, 14], [0, 5, 8], [5, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6761

theorem s_K5_p_6763 : FcLB (evalCNF [[2, 13], [5, 8], [5, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_499

theorem s_K5_p_6764 : FcLB (evalCNF [[2, 13], [0, 5, 8], [5, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6763

theorem s_K5_p_6765 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6743

theorem s_K5_p_6766 : FcLB (evalCNF [[2, 13], [3, 14], [5, 11], [0, 5, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6689

theorem s_K5_p_6767 : FcLB (evalCNF [[5, 8], [5, 10], [3, 10, 14], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6721 s_K5_p_6722

theorem s_K5_p_6768 : FcLB (evalCNF [[2, 13], [5, 8], [5, 10], [3, 10, 14], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6767

theorem s_K5_p_6769 : FcLB (evalCNF [[2, 13], [5, 10], [0, 5, 8], [3, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6768

theorem s_K5_p_6770 : FcLB (evalCNF [[0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6658

theorem s_K5_p_6771 : FcLB (evalCNF [[2], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6770

theorem s_K5_p_6772 : FcLB (evalCNF [[3, 10], [5, 8], [5, 10, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_498

theorem s_K5_p_6773 : FcLB (evalCNF [[2, 13], [3, 10], [5, 8], [5, 10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6772

theorem s_K5_p_6774 : FcLB (evalCNF [[2, 13], [3, 10], [5, 10, 11], [8, 11, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6775 : FcLB (evalCNF [[3, 10], [0, 5, 8], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6248

theorem s_K5_p_6776 : FcLB (evalCNF [[13], [3, 10], [0, 5, 8], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6775

theorem s_K5_p_6777 : FcLB (evalCNF [[3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6772

theorem s_K5_p_6778 : FcLB (evalCNF [[3, 10], [5, 8], [8, 11], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6115

theorem s_K5_p_6779 : FcLB (evalCNF [[3, 10], [8, 11], [0, 5, 8], [5, 10, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6778

theorem s_K5_p_6780 : FcLB (evalCNF [[2], [3, 10], [8, 11], [0, 5, 8], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6779

theorem s_K5_p_6781 : FcLB (evalCNF [[2, 13], [0, 5, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1415

theorem s_K5_p_6782 : FcLB (evalCNF [[10], [2, 13], [0, 5, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6781

theorem s_K5_p_6783 : FcLB (evalCNF [[2, 13], [5, 8], [5, 10, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_498

theorem s_K5_p_6784 : FcLB (evalCNF [[2, 13], [0, 5, 8], [5, 10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6783

theorem s_K5_p_6785 : FcLB (evalCNF [[2, 13], [5, 11], [0, 5, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6681

theorem s_K5_p_6786 : FcLB (evalCNF [[3], [2, 13], [5, 11], [0, 5, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6785

theorem s_K5_p_6787 : FcLB (evalCNF [[3, 10], [5, 8], [5, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6788 : FcLB (evalCNF [[13], [3, 10], [5, 8], [5, 10]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6787

theorem s_K5_p_6789 : FcLB (evalCNF [[3, 10], [5, 8], [5, 10], [8, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6790 : FcLB (evalCNF [[2, 13], [3, 10], [5, 8], [5, 10], [8, 13]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6788 s_K5_p_6789

theorem s_K5_p_6791 : FcLB (evalCNF [[2, 13], [3, 10], [5, 10], [8, 13], [0, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6790

theorem s_K5_p_6792 : FcLB (evalCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]]) 10 :=
  have hn : isNormCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 0 false = [[2, 13], [3, 10], [5, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 0 true = [[2, 13], [3, 10], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[2, 13], [3, 10], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 2 false = [[13], [3, 10], [0, 5, 8], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[13], [3, 10], [0, 5, 8], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 2 true = [[3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 3 false = [[10], [2, 13], [0, 5, 8], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10], [2, 13], [0, 5, 8], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 3 true = [[2, 13], [0, 5, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[2, 13], [0, 5, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 5 false = [[0, 8], [2, 13], [3, 10], [10, 11], [8, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [2, 13], [3, 10], [10, 11], [8, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 5 true = [[2, 13], [3, 10], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 10], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 8 false = [[0, 5], [2, 13], [3, 10], [11, 13], [5, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 13], [3, 10], [11, 13], [5, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 8 true = [[2, 13], [3, 10], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [3, 10], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 10 false = [[3], [2, 13], [5, 11], [0, 5, 8], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3], [2, 13], [5, 11], [0, 5, 8], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 10 true = [[2, 13], [0, 5, 8], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [0, 5, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 11 false = [[2, 13], [3, 10], [5, 10], [8, 13], [0, 5, 8]] := rfl
  have hn0_11 : isNormCNF [[2, 13], [3, 10], [5, 10], [8, 13], [0, 5, 8]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 11 true = [[2, 13], [3, 10], [0, 5, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [3, 10], [0, 5, 8]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 13 false = [[2], [3, 10], [8, 11], [0, 5, 8], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[2], [3, 10], [8, 11], [0, 5, 8], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] 13 true = [[3, 10], [0, 5, 8], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 10], [0, 5, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 10, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6774)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6773) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6774) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6774)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6777) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6777) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6777) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6777) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6777) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6777)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6776) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6780) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6777) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6777)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6784) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6784) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km4 hn hn0_3 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6784) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6784) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6784)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6782) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6784) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6784)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6791) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1706) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6780) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1706)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6791) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6277)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6277) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6780) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6277)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6791) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6786)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6786) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6780) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6786)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6791) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6791) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6780) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6791)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6793 : FcLB (evalCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 0 false = [[2, 13], [5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 0 true = [[2, 13], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 13], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 2 false = [[13], [0, 5, 8], [3, 10, 14], [5, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[13], [0, 5, 8], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 2 true = [[0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 3 false = [[2, 13], [10, 14], [0, 5, 8], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[2, 13], [10, 14], [0, 5, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 3 true = [[2, 13], [0, 5, 8], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[2, 13], [0, 5, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 5 false = [[0, 8], [2, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [2, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 5 true = [[2, 13], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 13], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 8 false = [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 13], [3, 10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 8 true = [[2, 13], [3, 10, 14], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 13], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 10 false = [[2, 13], [3, 14], [5, 11], [0, 5, 8], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[2, 13], [3, 14], [5, 11], [0, 5, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 10 true = [[2, 13], [0, 5, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 13], [0, 5, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 11 false = [[2, 13], [5, 10], [0, 5, 8], [3, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[2, 13], [5, 10], [0, 5, 8], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 11 true = [[2, 13], [0, 5, 8], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 13], [0, 5, 8], [3, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 13 false = [[2], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 13 true = [[0, 5, 8], [3, 10, 14], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [3, 10, 14], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 14 false = [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [8, 11, 13, 14]] 14 true = [[2, 13], [0, 5, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 13], [0, 5, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6747)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6744) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6747) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6747)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km3 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km3 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km3 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km3 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km4 hn hn0_2 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6765)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6765) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6765)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6764)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6764)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6764)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6764)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6762) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6764) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1637) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1637)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6283)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6283) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6283)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6766)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6771)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6769) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6771) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6771)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6794 : FcLB (evalCNF [[2, 13], [0, 5, 8], [3, 10, 14], [5, 10, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6793

theorem s_K5_p_6795 : FcLB (evalCNF [[2, 13], [0, 5, 8], [3, 10, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6794

theorem s_K5_p_6796 : FcLB (evalCNF [[5, 8], [5, 10, 11], [10, 12, 14], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6029

theorem s_K5_p_6797 : FcLB (evalCNF [[2, 12], [5, 8], [5, 10, 11], [10, 12, 14], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6796

theorem s_K5_p_6798 : FcLB (evalCNF [[2, 12], [5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6797

theorem s_K5_p_6799 : FcLB (evalCNF [[2, 12], [1, 10, 11], [4, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6291

theorem s_K5_p_6800 : FcLB (evalCNF [[2, 12], [1, 10, 11], [10, 12, 14], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6799

theorem s_K5_p_6801 : FcLB (evalCNF [[2, 12], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6800

theorem s_K5_p_6802 : FcLB (evalCNF [[0, 8], [2, 12], [1, 10, 11], [10, 12, 14], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1460

theorem s_K5_p_6803 : FcLB (evalCNF [[0, 5], [2, 12], [4, 11, 14], [10, 12, 14], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6328

theorem s_K5_p_6804 : FcLB (evalCNF [[2, 12], [0, 5, 8], [5, 10, 11], [10, 12, 14], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6797

theorem s_K5_p_6805 : FcLB (evalCNF [[5, 8], [5, 11], [4, 8, 11]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_6806 : FcLB (evalCNF [[5, 8], [1, 5, 11], [4, 8, 11]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6805

theorem s_K5_p_6807 : FcLB (evalCNF [[0, 5, 8], [1, 5, 11], [4, 8, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6806

theorem s_K5_p_6808 : FcLB (evalCNF [[0, 5, 8], [1, 5, 11], [4, 8, 11, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6807

theorem s_K5_p_6809 : FcLB (evalCNF [[0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6808

theorem s_K5_p_6810 : FcLB (evalCNF [[12], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6809

theorem s_K5_p_6811 : FcLB (evalCNF [[5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6796

theorem s_K5_p_6812 : FcLB (evalCNF [[0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6811

theorem s_K5_p_6813 : FcLB (evalCNF [[2, 12], [5, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6029

theorem s_K5_p_6814 : FcLB (evalCNF [[2, 12], [5, 8], [8, 11, 14], [10, 12, 14], [1, 5, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6813

theorem s_K5_p_6815 : FcLB (evalCNF [[2, 12], [0, 5, 8], [8, 11, 14], [10, 12, 14], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6814

theorem s_K5_p_6816 : FcLB (evalCNF [[2, 12], [5, 8], [5, 11], [12, 14], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6691

theorem s_K5_p_6817 : FcLB (evalCNF [[2, 12], [5, 8], [12, 14], [1, 5, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6816

theorem s_K5_p_6818 : FcLB (evalCNF [[2, 12], [12, 14], [0, 5, 8], [1, 5, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6817

theorem s_K5_p_6819 : FcLB (evalCNF [[2, 12], [5, 10], [0, 5, 8], [4, 8, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6735

theorem s_K5_p_6820 : FcLB (evalCNF [[2, 12], [0, 5, 8], [1, 5, 10], [4, 8, 14], [10, 12, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6819

theorem s_K5_p_6821 : FcLB (evalCNF [[10, 14], [0, 5, 8], [5, 10, 11], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6028 s_K5_p_594

theorem s_K5_p_6822 : FcLB (evalCNF [[10, 14], [0, 5, 8], [5, 10, 11], [4, 8, 11, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6821

theorem s_K5_p_6823 : FcLB (evalCNF [[10, 14], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6822

theorem s_K5_p_6824 : FcLB (evalCNF [[2], [10, 14], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6823

theorem s_K5_p_6825 : FcLB (evalCNF [[12], [5, 8], [5, 11], [8, 11]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_300

theorem s_K5_p_6826 : FcLB (evalCNF [[5, 8], [8, 11], [10, 12], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6825

theorem s_K5_p_6827 : FcLB (evalCNF [[2, 12], [5, 8], [8, 11], [10, 12], [5, 10, 11]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6134 s_K5_p_6826

theorem s_K5_p_6828 : FcLB (evalCNF [[2, 12], [5, 8], [10, 12], [4, 8, 11], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6827

theorem s_K5_p_6829 : FcLB (evalCNF [[2, 12], [5, 8], [10, 12], [4, 8, 11], [1, 5, 10, 11]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6828

theorem s_K5_p_6830 : FcLB (evalCNF [[2, 12], [10, 12], [0, 5, 8], [4, 8, 11], [1, 5, 10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6829

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6831 : FcLB (evalCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]]) 13 :=
  have hn : isNormCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 0 false = [[2, 12], [5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 0 true = [[2, 12], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_1 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 1 false = [[2, 12], [0, 5, 8], [5, 10, 11], [10, 12, 14], [4, 8, 11, 14]] := rfl
  have hn0_1 : isNormCNF [[2, 12], [0, 5, 8], [5, 10, 11], [10, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr1_1 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 1 true = [[2, 12], [0, 5, 8], [10, 12, 14], [4, 8, 11, 14]] := rfl
  have hn1_1 : isNormCNF [[2, 12], [0, 5, 8], [10, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 2 false = [[12], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[12], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 2 true = [[0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_4 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 4 false = [[2, 12], [0, 5, 8], [8, 11, 14], [10, 12, 14], [1, 5, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[2, 12], [0, 5, 8], [8, 11, 14], [10, 12, 14], [1, 5, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 4 true = [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 5 false = [[0, 8], [2, 12], [1, 10, 11], [10, 12, 14], [4, 8, 11, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [2, 12], [1, 10, 11], [10, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 5 true = [[2, 12], [10, 12, 14], [4, 8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12], [10, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 8 false = [[0, 5], [2, 12], [4, 11, 14], [10, 12, 14], [1, 5, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 12], [4, 11, 14], [10, 12, 14], [1, 5, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 8 true = [[2, 12], [10, 12, 14], [1, 5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 12], [10, 12, 14], [1, 5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 10 false = [[2, 12], [12, 14], [0, 5, 8], [1, 5, 11], [4, 8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[2, 12], [12, 14], [0, 5, 8], [1, 5, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 10 true = [[2, 12], [0, 5, 8], [4, 8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[2, 12], [0, 5, 8], [4, 8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 11 false = [[2, 12], [0, 5, 8], [1, 5, 10], [4, 8, 14], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[2, 12], [0, 5, 8], [1, 5, 10], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 11 true = [[2, 12], [0, 5, 8], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[2, 12], [0, 5, 8], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 12 false = [[2], [10, 14], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2], [10, 14], [0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 12 true = [[0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 14 false = [[2, 12], [10, 12], [0, 5, 8], [4, 8, 11], [1, 5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[2, 12], [10, 12], [0, 5, 8], [4, 8, 11], [1, 5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[2, 12], [0, 5, 8], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 14]] 14 true = [[2, 12], [0, 5, 8], [1, 5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 12], [0, 5, 8], [1, 5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 5, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6801)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6798) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6801) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6801)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6818)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6804)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6804) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6804)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km4 hn hn0_2 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6812)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6810) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6812) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6812)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6815) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6815) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6815)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6815) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6815) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6802)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6802) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6802)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6803)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6803) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6803)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6818)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6818)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6818) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6818)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6820)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6820) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6820)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6824) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6830) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6824)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6832 : FcLB (evalCNF [[2, 12], [0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6831

theorem s_K5_p_6833 : FcLB (evalCNF [[5, 8], [12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_502

theorem s_K5_p_6834 : FcLB (evalCNF [[5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6833

theorem s_K5_p_6835 : FcLB (evalCNF [[10, 12], [12, 13], [8, 11, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_485

theorem s_K5_p_6836 : FcLB (evalCNF [[10, 12], [12, 13], [5, 10, 11], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1461 s_K5_p_6835

theorem s_K5_p_6837 : FcLB (evalCNF [[12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6836

theorem s_K5_p_6838 : FcLB (evalCNF [[2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6837

theorem s_K5_p_6839 : FcLB (evalCNF [[0, 5], [11, 13], [2, 12, 13], [3, 10, 12], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6348

theorem s_K5_p_6840 : FcLB (evalCNF [[12, 13], [0, 5, 8], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6833

theorem s_K5_p_6841 : FcLB (evalCNF [[0, 5, 8], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6777

theorem s_K5_p_6842 : FcLB (evalCNF [[2, 12], [5, 8], [8, 11], [3, 10, 12], [5, 10, 11]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6827

theorem s_K5_p_6843 : FcLB (evalCNF [[2, 12], [8, 11], [0, 5, 8], [3, 10, 12], [5, 10, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6842

theorem s_K5_p_6844 : FcLB (evalCNF [[5, 8], [10, 12], [2, 12, 13], [5, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_502

theorem s_K5_p_6845 : FcLB (evalCNF [[10, 12], [0, 5, 8], [2, 12, 13], [5, 10, 11], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6844

theorem s_K5_p_6846 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [5, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6784

theorem s_K5_p_6847 : FcLB (evalCNF [[3, 12], [5, 11], [0, 5, 8], [2, 12, 13], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6697

theorem s_K5_p_6848 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13], [12, 13], [3, 10, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_496

theorem s_K5_p_6849 : FcLB (evalCNF [[5, 8], [5, 10], [8, 13], [2, 12, 13], [3, 10, 12]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6848

theorem s_K5_p_6850 : FcLB (evalCNF [[5, 10], [8, 13], [0, 5, 8], [2, 12, 13], [3, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6849

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6851 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]]) 12 :=
  have hn : isNormCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 0 false = [[5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 0 true = [[2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 2 false = [[12, 13], [0, 5, 8], [3, 10, 12], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 8], [3, 10, 12], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 2 true = [[0, 5, 8], [3, 10, 12], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [3, 10, 12], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 3 false = [[10, 12], [0, 5, 8], [2, 12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10, 12], [0, 5, 8], [2, 12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 3 true = [[0, 5, 8], [2, 12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [2, 12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 5 false = [[0, 8], [10, 11], [2, 12, 13], [3, 10, 12], [8, 11, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [10, 11], [2, 12, 13], [3, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 5 true = [[2, 12, 13], [3, 10, 12], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 10, 12], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 8 false = [[0, 5], [11, 13], [2, 12, 13], [3, 10, 12], [5, 10, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [11, 13], [2, 12, 13], [3, 10, 12], [5, 10, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 8 true = [[2, 12, 13], [3, 10, 12], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 12, 13], [3, 10, 12], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 10 false = [[3, 12], [5, 11], [0, 5, 8], [2, 12, 13], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[3, 12], [5, 11], [0, 5, 8], [2, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 10 true = [[0, 5, 8], [2, 12, 13], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [2, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 11 false = [[5, 10], [8, 13], [0, 5, 8], [2, 12, 13], [3, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [8, 13], [0, 5, 8], [2, 12, 13], [3, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 11 true = [[0, 5, 8], [2, 12, 13], [3, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 12 false = [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [3, 10], [0, 5, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 12 true = [[0, 5, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 13 false = [[2, 12], [8, 11], [0, 5, 8], [3, 10, 12], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [8, 11], [0, 5, 8], [3, 10, 12], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [8, 11, 13]] 13 true = [[0, 5, 8], [3, 10, 12], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [3, 10, 12], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6839)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6838)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6834) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6838) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6838)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6841)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6840) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6841) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6843)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6846) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6846)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6846) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6846)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6846) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6847)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6846) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6846)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6846) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6792)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6845) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6846) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6846)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1772)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1772) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6843) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1772)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6839)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6839)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6839)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6839) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6843) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6839)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6847)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6847)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6847) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6843) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6847)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6850)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6850) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6843) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6850)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6792) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6843) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6792)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6852 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [5, 10, 11], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6851

theorem s_K5_p_6853 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [1, 5, 10, 11], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6852

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6854 : FcLB (evalCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 0 false = [[5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 0 true = [[2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 1 false = [[0, 5, 8], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[0, 5, 8], [2, 12, 13], [5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 1 true = [[0, 5, 8], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 2 false = [[12, 13], [0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[12, 13], [0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 2 true = [[0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 3 false = [[0, 5, 8], [2, 12, 13], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 5, 8], [2, 12, 13], [10, 12, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 3 true = [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 4 false = [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 4 true = [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 5 false = [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 5 true = [[2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 8 false = [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 8 true = [[2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 10 false = [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[0, 5, 8], [1, 5, 11], [2, 12, 13], [3, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 10 true = [[0, 5, 8], [2, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 5, 8], [2, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 11 false = [[0, 5, 8], [1, 5, 10], [2, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[0, 5, 8], [1, 5, 10], [2, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 11 true = [[0, 5, 8], [2, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 12 false = [[2, 13], [0, 5, 8], [3, 10, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 13], [0, 5, 8], [3, 10, 14], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 12 true = [[0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 13 false = [[2, 12], [0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 12], [0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 13 true = [[0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [1, 5, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 14 false = [[0, 5, 8], [2, 12, 13], [3, 10, 12], [1, 5, 10, 11], [4, 8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 5, 8], [2, 12, 13], [3, 10, 12], [1, 5, 10, 11], [4, 8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 14 true = [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [2, 12, 13], [1, 5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6652) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6653) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6653)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km3 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km3 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km3 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6655) (fg_km2_d2 hn hn1_1 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6655)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6663)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6657) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6663) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6663)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_6666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6666)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6666) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6666) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km3 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6670) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_6670) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3464)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6654)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6654) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6654)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6707)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6707) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6707)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6742)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6742) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6742)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6795)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6795) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6795)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6832) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6853) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6832)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6855 : FcLB (evalCNF [[5, 8], [12, 14], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_332

theorem s_K5_p_6856 : FcLB (evalCNF [[5, 8], [3, 12, 14], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6855

theorem s_K5_p_6857 : FcLB (evalCNF [[5, 8], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6856

theorem s_K5_p_6858 : FcLB (evalCNF [[5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6857

theorem s_K5_p_6859 : FcLB (evalCNF [[3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_2510

theorem s_K5_p_6860 : FcLB (evalCNF [[0, 5], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6460

theorem s_K5_p_6861 : FcLB (evalCNF [[0, 5, 8], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6857

theorem s_K5_p_6862 : FcLB (evalCNF [[5, 8], [3, 12, 14], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6856

theorem s_K5_p_6863 : FcLB (evalCNF [[0, 5, 8], [3, 12, 14], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6862

theorem s_K5_p_6864 : FcLB (evalCNF [[5, 8], [12, 14], [5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6855

theorem s_K5_p_6865 : FcLB (evalCNF [[5, 8], [12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6864

theorem s_K5_p_6866 : FcLB (evalCNF [[12, 14], [0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6865

theorem s_K5_p_6867 : FcLB (evalCNF [[8, 13], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6868 : FcLB (evalCNF [[9, 13], [8, 11, 13]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6867

theorem s_K5_p_6869 : FcLB (evalCNF [[5], [9, 13], [11, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1048

theorem s_K5_p_6870 : FcLB (evalCNF [[5, 9], [9, 13]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6871 : FcLB (evalCNF [[9, 13], [5, 9, 11]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6870

theorem s_K5_p_6872 : FcLB (evalCNF [[13], [5, 8], [5, 11]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6021

theorem s_K5_p_6873 : FcLB (evalCNF [[5, 8], [8, 11, 13]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6023

theorem s_K5_p_6874 : FcLB (evalCNF [[5, 8], [5, 9], [8, 13], [9, 13]]) 3 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_K5_p_6875 : FcLB (evalCNF [[5], [9, 13]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_7

theorem s_K5_p_6876 : FcLB (evalCNF [[5, 8], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6875

theorem s_K5_p_6877 : FcLB (evalCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]]) 6 :=
  have hn : isNormCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 5 false = [[8], [9, 11], [9, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 5 true = [[9, 13], [8, 11, 13]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 8 false = [[5], [9, 13], [11, 13]] := rfl
  have hn0_8 : isNormCNF [[5], [9, 13], [11, 13]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 8 true = [[9, 13], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[9, 13], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 9 false = [[13], [5, 8], [5, 11]] := rfl
  have hn0_9 : isNormCNF [[13], [5, 8], [5, 11]] = true := rfl
  have hr1_9 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 9 true = [[5, 8], [8, 11, 13]] := rfl
  have hn1_9 : isNormCNF [[5, 8], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 11 false = [[5, 8], [5, 9], [8, 13], [9, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 8], [5, 9], [8, 13], [9, 13]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 11 true = [[5, 8], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 13 false = [[9], [5, 8], [8, 11]] := rfl
  have hn0_13 : isNormCNF [[9], [5, 8], [8, 11]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] 13 true = [[5, 8], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [5, 8, 9, 11, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6868) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6868) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6868) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6868)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3749) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6868) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6868)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6869) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6869) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6871) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6869) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6869) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6871) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6871)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6869) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6869) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6871) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6871)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6872) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6872) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6873) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6873)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6872) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6872) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6873) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6873)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6874) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6874) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6876) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6876)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_6878 : FcLB (evalCNF [[5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6877 s_K5_p_324

theorem s_K5_p_6879 : FcLB (evalCNF [[5, 8], [2, 9, 13], [5, 9, 11], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6878

theorem s_K5_p_6880 : FcLB (evalCNF [[5, 8], [2, 9, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6879

theorem s_K5_p_6881 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6880

theorem s_K5_p_6882 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6881

theorem s_K5_p_6883 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9, 11], [2, 9, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6882

theorem s_K5_p_6884 : FcLB (evalCNF [[5, 8], [3, 12, 14], [5, 9, 11], [9, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_332

theorem s_K5_p_6885 : FcLB (evalCNF [[5, 8], [3, 12, 14], [5, 9, 11], [2, 9, 12, 13], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6884

theorem s_K5_p_6886 : FcLB (evalCNF [[5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6885

theorem s_K5_p_6887 : FcLB (evalCNF [[0, 5, 8], [3, 12, 14], [1, 5, 9, 11], [2, 9, 12, 13], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6886

theorem s_K5_p_6888 : FcLB (evalCNF [[5, 8], [5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_323

theorem s_K5_p_6889 : FcLB (evalCNF [[5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6888

theorem s_K5_p_6890 : FcLB (evalCNF [[1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1485

theorem s_K5_p_6891 : FcLB (evalCNF [[0, 5], [5, 9], [13, 14], [3, 12, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6369

theorem s_K5_p_6892 : FcLB (evalCNF [[0, 5], [13, 14], [1, 5, 9], [3, 12, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6891

theorem s_K5_p_6893 : FcLB (evalCNF [[5, 9], [0, 5, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6888

theorem s_K5_p_6894 : FcLB (evalCNF [[0, 5, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1492

theorem s_K5_p_6895 : FcLB (evalCNF [[1, 5], [5, 8], [12, 13], [3, 12, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6716

theorem s_K5_p_6896 : FcLB (evalCNF [[1, 5], [12, 13], [0, 5, 8], [3, 12, 14], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6895

theorem s_K5_p_6897 : FcLB (evalCNF [[5, 8], [12, 14], [1, 5, 9], [8, 13, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_323

theorem s_K5_p_6898 : FcLB (evalCNF [[12, 14], [0, 5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6897

theorem s_K5_p_6899 : FcLB (evalCNF [[5, 8], [5, 9], [9, 13], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6900 : FcLB (evalCNF [[5, 8], [5, 9], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_408

theorem s_K5_p_6901 : FcLB (evalCNF [[5, 8], [5, 9], [8, 13, 14], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6899 s_K5_p_6900

theorem s_K5_p_6902 : FcLB (evalCNF [[5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6901

theorem s_K5_p_6903 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6902

theorem s_K5_p_6904 : FcLB (evalCNF [[3, 14], [5, 8], [5, 9], [9, 13], [8, 13, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_771 s_K5_p_6899

theorem s_K5_p_6905 : FcLB (evalCNF [[14], [5, 8], [9, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6876

theorem s_K5_p_6906 : FcLB (evalCNF [[3, 14], [5, 8], [9, 13], [8, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_772 s_K5_p_1499 s_K5_p_6905 s_K5_p_1505 s_K5_p_1509

theorem s_K5_p_6907 : FcLB (evalCNF [[3, 14], [5, 8], [9, 13], [1, 5, 9], [8, 13, 14]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6904 s_K5_p_6906

theorem s_K5_p_6908 : FcLB (evalCNF [[3, 14], [9, 13], [0, 5, 8], [1, 5, 9], [8, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6907

theorem s_K5_p_6909 : FcLB (evalCNF [[5, 8], [5, 9], [8, 13], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6910 : FcLB (evalCNF [[3, 12], [5, 8], [5, 9], [8, 13], [9, 12, 13]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_409 s_K5_p_6909

theorem s_K5_p_6911 : FcLB (evalCNF [[5], [8, 13]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_54

theorem s_K5_p_6912 : FcLB (evalCNF [[5, 9], [8, 13]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6911

theorem s_K5_p_6913 : FcLB (evalCNF [[12], [5, 9], [8, 13]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6912

theorem s_K5_p_6914 : FcLB (evalCNF [[3, 12], [5, 9], [8, 13], [9, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 3) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_410 s_K5_p_1512 s_K5_p_6913 s_K5_p_1516 s_K5_p_1520

theorem s_K5_p_6915 : FcLB (evalCNF [[3, 12], [5, 9], [8, 13], [0, 5, 8], [9, 12, 13]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6910 s_K5_p_6914

theorem s_K5_p_6916 : FcLB (evalCNF [[3, 12], [8, 13], [0, 5, 8], [1, 5, 9], [9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6915

theorem s_K5_p_6917 : FcLB (evalCNF [[5, 8], [5, 9], [8, 14], [9, 12], [3, 12, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_322

theorem s_K5_p_6918 : FcLB (evalCNF [[5, 8], [8, 14], [9, 12], [1, 5, 9], [3, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6917

theorem s_K5_p_6919 : FcLB (evalCNF [[8, 14], [9, 12], [0, 5, 8], [1, 5, 9], [3, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6918

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6920 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]]) 12 :=
  have hn : isNormCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 0 false = [[5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 0 true = [[1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 1 false = [[5, 9], [0, 5, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[5, 9], [0, 5, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 1 true = [[0, 5, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 5, 8], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 3 false = [[12, 14], [0, 5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 3 true = [[0, 5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [1, 5, 9], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 5 false = [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 5 true = [[3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn1_5 : isNormCNF [[3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 8 false = [[0, 5], [13, 14], [1, 5, 9], [3, 12, 14], [9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [13, 14], [1, 5, 9], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 8 true = [[1, 5, 9], [3, 12, 14], [9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 5, 9], [3, 12, 14], [9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 9 false = [[1, 5], [12, 13], [0, 5, 8], [3, 12, 14], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1, 5], [12, 13], [0, 5, 8], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 9 true = [[0, 5, 8], [3, 12, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 12 false = [[3, 14], [9, 13], [0, 5, 8], [1, 5, 9], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[3, 14], [9, 13], [0, 5, 8], [1, 5, 9], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 12 true = [[0, 5, 8], [1, 5, 9], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [1, 5, 9], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 13 false = [[8, 14], [9, 12], [0, 5, 8], [1, 5, 9], [3, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[8, 14], [9, 12], [0, 5, 8], [1, 5, 9], [3, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 13 true = [[0, 5, 8], [1, 5, 9], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 14 false = [[3, 12], [8, 13], [0, 5, 8], [1, 5, 9], [9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [8, 13], [0, 5, 8], [1, 5, 9], [9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] 14 true = [[0, 5, 8], [1, 5, 9], [9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [1, 5, 9], [9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_6890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6890)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6889) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6890) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6890)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km4 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km4 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6894)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6893) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6894) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6894)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6903) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6903) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6903) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6903) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6903) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6903)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6898) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6903) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6916)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6919) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6916) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1528)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6919) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6892)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6892) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6916) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6892)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6919) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6896)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6896) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6916) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6896)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6919) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6908)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6908) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6916) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6908)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6919) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6919) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6916) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6919)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6921 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [9, 12, 13], [4, 8, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6920

theorem s_K5_p_6922 : FcLB (evalCNF [[0, 5, 8], [1, 5, 9], [3, 12, 14], [2, 9, 12, 13], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6921

theorem s_K5_p_6923 : FcLB (evalCNF [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6877

theorem s_K5_p_6924 : FcLB (evalCNF [[3], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6877

theorem s_K5_p_6925 : FcLB (evalCNF [[3, 14], [9, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6926 : FcLB (evalCNF [[5], [3, 14], [9, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6925

theorem s_K5_p_6927 : FcLB (evalCNF [[3, 14], [9, 13], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1499

theorem s_K5_p_6928 : FcLB (evalCNF [[3, 14], [5, 8], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6929 : FcLB (evalCNF [[3, 14], [5, 8], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6928

theorem s_K5_p_6930 : FcLB (evalCNF [[9], [3, 14], [5, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6928

theorem s_K5_p_6931 : FcLB (evalCNF [[3], [5, 9], [9, 13]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6870

theorem s_K5_p_6932 : FcLB (evalCNF [[3, 14], [5, 9], [9, 13]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6931

theorem s_K5_p_6933 : FcLB (evalCNF [[3, 14], [9, 13], [5, 9, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6932

theorem s_K5_p_6934 : FcLB (evalCNF [[3], [5, 8], [5, 11]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6021

theorem s_K5_p_6935 : FcLB (evalCNF [[3, 14], [5, 8], [5, 11]]) 4 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6934

theorem s_K5_p_6936 : FcLB (evalCNF [[13], [3, 14], [5, 8], [5, 11]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6935

theorem s_K5_p_6937 : FcLB (evalCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 3 false = [[14], [5, 8], [9, 13], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[14], [5, 8], [9, 13], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 3 true = [[5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hr0_5 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 5 false = [[8], [3, 14], [9, 11], [9, 13]] := rfl
  have hn0_5 : isNormCNF [[8], [3, 14], [9, 11], [9, 13]] = true := rfl
  have hr1_5 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 5 true = [[3, 14], [9, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 8 false = [[5], [3, 14], [9, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [3, 14], [9, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 8 true = [[3, 14], [9, 13], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [9, 13], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 9 false = [[13], [3, 14], [5, 8], [5, 11]] := rfl
  have hn0_9 : isNormCNF [[13], [3, 14], [5, 8], [5, 11]] = true := rfl
  have hr1_9 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 9 true = [[3, 14], [5, 8], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [5, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 11 false = [[3, 14], [5, 8], [5, 9], [9, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[3, 14], [5, 8], [5, 9], [9, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 11 true = [[3, 14], [5, 8], [9, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [5, 8], [9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 13 false = [[9], [3, 14], [5, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[9], [3, 14], [5, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 13 true = [[3, 14], [5, 8], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [5, 8], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 14 false = [[3], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [5, 8], [9, 13], [5, 9, 11], [8, 11, 13, 14]] 14 true = [[5, 8], [9, 13], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [9, 13], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [3, 5, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6923) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6923) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6923) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6923) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6923) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6923)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_331) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6923) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6923)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km5 hn hn1_8 hr0_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3772 rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6927)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3772 rfl (le_of_ble rfl) s_K5_p_6927) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6929) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6927)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6927)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6930) (fg_km5 hn hn1_13 hr0_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3772 rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6927)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6927) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6927)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km5 hn hn0_9 hr1_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6933 rfl (le_of_ble rfl) s_K5_p_6926) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6929)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6930) (fg_km5 hn hn1_13 hr1_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6933 rfl (le_of_ble rfl) s_K5_p_6926)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6926) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6929) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6930) (fg_km5 hn hn1_13 hr0_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6936 rfl (le_of_ble rfl) s_K5_p_6929) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6929) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6929)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6929) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6929)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6930) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6904)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6904) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6904)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6930) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6930) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6924)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6938 : FcLB (evalCNF [[3, 14], [5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6937

theorem s_K5_p_6939 : FcLB (evalCNF [[3, 14], [9, 13], [5, 9, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_423

theorem s_K5_p_6940 : FcLB (evalCNF [[3, 14], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6939

theorem s_K5_p_6941 : FcLB (evalCNF [[3, 14], [9, 13], [0, 5, 8], [5, 9, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6937

theorem s_K5_p_6942 : FcLB (evalCNF [[3, 14], [5, 8], [5, 9, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_325

theorem s_K5_p_6943 : FcLB (evalCNF [[3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6942

theorem s_K5_p_6944 : FcLB (evalCNF [[3, 14], [5, 8], [5, 9, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_432

theorem s_K5_p_6945 : FcLB (evalCNF [[2, 9], [3, 14], [5, 8], [5, 9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6944

theorem s_K5_p_6946 : FcLB (evalCNF [[2, 9], [3, 14], [5, 9, 11], [8, 11, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6947 : FcLB (evalCNF [[3, 14], [0, 5, 8], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1533

theorem s_K5_p_6948 : FcLB (evalCNF [[9], [3, 14], [0, 5, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6947

theorem s_K5_p_6949 : FcLB (evalCNF [[3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6944

theorem s_K5_p_6950 : FcLB (evalCNF [[3, 14], [5, 11], [0, 5, 8], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6679

theorem s_K5_p_6951 : FcLB (evalCNF [[2], [3, 14], [5, 11], [0, 5, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6950

theorem s_K5_p_6952 : FcLB (evalCNF [[2, 9], [0, 5, 8], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6391

theorem s_K5_p_6953 : FcLB (evalCNF [[14], [2, 9], [0, 5, 8], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6952

theorem s_K5_p_6954 : FcLB (evalCNF [[2, 9], [5, 8], [5, 9, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_432

theorem s_K5_p_6955 : FcLB (evalCNF [[2, 9], [0, 5, 8], [5, 9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6954

theorem s_K5_p_6956 : FcLB (evalCNF [[2, 9], [5, 8], [8, 11], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6135

theorem s_K5_p_6957 : FcLB (evalCNF [[2, 9], [8, 11], [0, 5, 8], [5, 9, 11]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6956

theorem s_K5_p_6958 : FcLB (evalCNF [[3], [2, 9], [8, 11], [0, 5, 8], [5, 9, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6957

theorem s_K5_p_6959 : FcLB (evalCNF [[3, 14], [5, 8], [8, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6960 : FcLB (evalCNF [[9], [3, 14], [5, 8], [8, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6959

theorem s_K5_p_6961 : FcLB (evalCNF [[3, 14], [5, 8], [5, 9], [8, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_6962 : FcLB (evalCNF [[2, 9], [3, 14], [5, 8], [5, 9], [8, 14]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6960 s_K5_p_6961

theorem s_K5_p_6963 : FcLB (evalCNF [[2, 9], [3, 14], [5, 9], [8, 14], [0, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6962

theorem s_K5_p_6964 : FcLB (evalCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]]) 10 :=
  have hn : isNormCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_0 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 0 false = [[2, 9], [3, 14], [5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hr1_0 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 0 true = [[2, 9], [3, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9], [3, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 2 false = [[9], [3, 14], [0, 5, 8], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[9], [3, 14], [0, 5, 8], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 2 true = [[3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_3 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 3 false = [[14], [2, 9], [0, 5, 8], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[14], [2, 9], [0, 5, 8], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 3 true = [[2, 9], [0, 5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_3 : isNormCNF [[2, 9], [0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 5 false = [[0, 8], [2, 9], [3, 14], [9, 11], [8, 11, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [2, 9], [3, 14], [9, 11], [8, 11, 14]] = true := rfl
  have hr1_5 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 5 true = [[2, 9], [3, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9], [3, 14], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 8 false = [[0, 5], [2, 9], [3, 14], [11, 14], [5, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [2, 9], [3, 14], [11, 14], [5, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 8 true = [[2, 9], [3, 14], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9], [3, 14], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 9 false = [[2], [3, 14], [5, 11], [0, 5, 8], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[2], [3, 14], [5, 11], [0, 5, 8], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 9 true = [[3, 14], [0, 5, 8], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [0, 5, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 11 false = [[2, 9], [3, 14], [5, 9], [8, 14], [0, 5, 8]] := rfl
  have hn0_11 : isNormCNF [[2, 9], [3, 14], [5, 9], [8, 14], [0, 5, 8]] = true := rfl
  have hr1_11 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 11 true = [[2, 9], [3, 14], [0, 5, 8]] := rfl
  have hn1_11 : isNormCNF [[2, 9], [3, 14], [0, 5, 8]] = true := rfl
  have hr0_14 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 14 false = [[3], [2, 9], [8, 11], [0, 5, 8], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[3], [2, 9], [8, 11], [0, 5, 8], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] 14 true = [[2, 9], [0, 5, 8], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[2, 9], [0, 5, 8], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 9, 11, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6946)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6946)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6946)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6946)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6945) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6946) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6946)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6949) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6949) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6949) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km4 hn hn0_2 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6949) (fg_km1_d1 hn hr1_2 rfl (le_of_ble rfl) s_K5_p_6949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6949) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6949)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6948) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6949) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6949)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6955) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6955) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6955) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6955) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6955)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6953) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6958) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6955) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6955)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6963) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1668)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1668) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6958) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1668)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6963) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6390)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6390) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6958) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6390)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6963) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6951)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6951) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6958) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6951)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6963) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6963) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6958) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6963)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6965 : FcLB (evalCNF [[5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6878

theorem s_K5_p_6966 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6965

theorem s_K5_p_6967 : FcLB (evalCNF [[3, 14], [5, 8], [5, 9], [2, 9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6904

theorem s_K5_p_6968 : FcLB (evalCNF [[3, 14], [5, 9], [0, 5, 8], [2, 9, 13], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6967

theorem s_K5_p_6969 : FcLB (evalCNF [[0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6878

theorem s_K5_p_6970 : FcLB (evalCNF [[3], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6969

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6971 : FcLB (evalCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 0 false = [[3, 14], [5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 0 true = [[3, 14], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[3, 14], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 2 false = [[3, 14], [9, 13], [0, 5, 8], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[3, 14], [9, 13], [0, 5, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 2 true = [[3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 3 false = [[14], [0, 5, 8], [2, 9, 13], [5, 9, 11]] := rfl
  have hn0_3 : isNormCNF [[14], [0, 5, 8], [2, 9, 13], [5, 9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 3 true = [[0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 5 false = [[0, 8], [3, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [3, 14], [9, 11], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 5 true = [[3, 14], [2, 9, 13], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[3, 14], [2, 9, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 8 false = [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [3, 14], [2, 9, 13], [5, 9, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 8 true = [[3, 14], [2, 9, 13], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[3, 14], [2, 9, 13], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 9 false = [[2, 13], [3, 14], [5, 11], [0, 5, 8], [8, 11, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 13], [3, 14], [5, 11], [0, 5, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 9 true = [[3, 14], [0, 5, 8], [8, 11, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [0, 5, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 11 false = [[3, 14], [5, 9], [0, 5, 8], [2, 9, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[3, 14], [5, 9], [0, 5, 8], [2, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 11 true = [[3, 14], [0, 5, 8], [2, 9, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [0, 5, 8], [2, 9, 13]] = true := rfl
  have hr0_13 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 13 false = [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 13 true = [[3, 14], [0, 5, 8], [5, 9, 11]] := rfl
  have hn1_13 : isNormCNF [[3, 14], [0, 5, 8], [5, 9, 11]] = true := rfl
  have hr0_14 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 14 false = [[3], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [8, 11, 13, 14]] 14 true = [[0, 5, 8], [2, 9, 13], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [2, 9, 13], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 9, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6940)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6938) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6940) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6940)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6943)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_13 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6941) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6943) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6943)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km3 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6966)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6966) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_6966)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1638) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1638)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6404)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6404) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6404)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6766)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6766) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6766)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_6964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6968) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km4 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6970) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6964)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6972 : FcLB (evalCNF [[3, 14], [0, 5, 8], [2, 9, 13], [5, 9, 11], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6971

theorem s_K5_p_6973 : FcLB (evalCNF [[3, 14], [0, 5, 8], [2, 9, 13], [1, 5, 9, 11], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6972

theorem s_K5_p_6974 : FcLB (evalCNF [[5, 8], [9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_326

theorem s_K5_p_6975 : FcLB (evalCNF [[5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6974

theorem s_K5_p_6976 : FcLB (evalCNF [[9, 12], [12, 14], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_309

theorem s_K5_p_6977 : FcLB (evalCNF [[9, 12], [12, 14], [5, 9, 11], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1547 s_K5_p_6976

theorem s_K5_p_6978 : FcLB (evalCNF [[9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6977

theorem s_K5_p_6979 : FcLB (evalCNF [[2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6978

theorem s_K5_p_6980 : FcLB (evalCNF [[0, 5], [11, 14], [2, 9, 12], [3, 12, 14], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6410

theorem s_K5_p_6981 : FcLB (evalCNF [[9, 12], [0, 5, 8], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6974

theorem s_K5_p_6982 : FcLB (evalCNF [[0, 5, 8], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6949

theorem s_K5_p_6983 : FcLB (evalCNF [[2, 12], [5, 11], [0, 5, 8], [3, 12, 14], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6692

theorem s_K5_p_6984 : FcLB (evalCNF [[5, 8], [12, 14], [2, 9, 12], [5, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_326

theorem s_K5_p_6985 : FcLB (evalCNF [[12, 14], [0, 5, 8], [2, 9, 12], [5, 9, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6984

theorem s_K5_p_6986 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [5, 9, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6955

theorem s_K5_p_6987 : FcLB (evalCNF [[5, 8], [8, 11], [9, 12], [5, 9, 11]]) 6 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6825

theorem s_K5_p_6988 : FcLB (evalCNF [[3, 12], [5, 8], [8, 11], [9, 12], [5, 9, 11]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6136 s_K5_p_6987

theorem s_K5_p_6989 : FcLB (evalCNF [[3, 12], [5, 8], [8, 11], [2, 9, 12], [5, 9, 11]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6988

theorem s_K5_p_6990 : FcLB (evalCNF [[3, 12], [8, 11], [0, 5, 8], [2, 9, 12], [5, 9, 11]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6989

theorem s_K5_p_6991 : FcLB (evalCNF [[5, 8], [5, 9], [8, 14], [2, 9, 12], [3, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6917

theorem s_K5_p_6992 : FcLB (evalCNF [[5, 9], [8, 14], [0, 5, 8], [2, 9, 12], [3, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6991

set_option maxHeartbeats 4000000 in
theorem s_K5_p_6993 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]]) 12 :=
  have hn : isNormCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 0 false = [[5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 0 true = [[2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_0 : isNormCNF [[2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 2 false = [[9, 12], [0, 5, 8], [3, 12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_2 : isNormCNF [[9, 12], [0, 5, 8], [3, 12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 2 true = [[0, 5, 8], [3, 12, 14], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 5, 8], [3, 12, 14], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 3 false = [[12, 14], [0, 5, 8], [2, 9, 12], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_3 : isNormCNF [[12, 14], [0, 5, 8], [2, 9, 12], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 3 true = [[0, 5, 8], [2, 9, 12], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 5, 8], [2, 9, 12], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_5 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 5 false = [[0, 8], [9, 11], [2, 9, 12], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_5 : isNormCNF [[0, 8], [9, 11], [2, 9, 12], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_5 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 5 true = [[2, 9, 12], [3, 12, 14], [8, 11, 14]] := rfl
  have hn1_5 : isNormCNF [[2, 9, 12], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 8 false = [[0, 5], [11, 14], [2, 9, 12], [3, 12, 14], [5, 9, 11]] := rfl
  have hn0_8 : isNormCNF [[0, 5], [11, 14], [2, 9, 12], [3, 12, 14], [5, 9, 11]] = true := rfl
  have hr1_8 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 8 true = [[2, 9, 12], [3, 12, 14], [5, 9, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 9, 12], [3, 12, 14], [5, 9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 9 false = [[2, 12], [5, 11], [0, 5, 8], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_9 : isNormCNF [[2, 12], [5, 11], [0, 5, 8], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_9 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 9 true = [[0, 5, 8], [3, 12, 14], [8, 11, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 5, 8], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 11 false = [[5, 9], [8, 14], [0, 5, 8], [2, 9, 12], [3, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 9], [8, 14], [0, 5, 8], [2, 9, 12], [3, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 11 true = [[0, 5, 8], [2, 9, 12], [3, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 12 false = [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 9], [3, 14], [0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 12 true = [[0, 5, 8], [5, 9, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 5, 8], [5, 9, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 14 false = [[3, 12], [8, 11], [0, 5, 8], [2, 9, 12], [5, 9, 11]] := rfl
  have hn0_14 : isNormCNF [[3, 12], [8, 11], [0, 5, 8], [2, 9, 12], [5, 9, 11]] = true := rfl
  have hr1_14 : restrictCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [8, 11, 14]] 14 true = [[0, 5, 8], [2, 9, 12], [5, 9, 11]] := rfl
  have hn1_14 : isNormCNF [[0, 5, 8], [2, 9, 12], [5, 9, 11]] = true := rfl
  cnf_first_gate (vs := [0, 2, 3, 5, 8, 9, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_6979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km4 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_1741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6979)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6975) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6979) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6979)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_6982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km4 hn hn1_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6982)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6981) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6982) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6982)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_K5_p_6986) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_K5_p_6986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6986) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_6986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6986) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6986) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6986)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6986) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6964)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_6985) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6986) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6990)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1741)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1741) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6990) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1741)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_6980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6980)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6980) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6990) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6980)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km3 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_6983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6983)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6983) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6990) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6983)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_6992)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6992) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6990) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6992)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6964) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_6990) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_6964)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_6994 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [5, 9, 11], [4, 8, 11, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6993

theorem s_K5_p_6995 : FcLB (evalCNF [[0, 5, 8], [2, 9, 12], [3, 12, 14], [1, 5, 9, 11], [4, 8, 11, 14]]) 14 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6994

theorem s_K5_p_6996 : FcLB (evalCNF [[5, 8], [5, 9, 11], [8, 11, 13], [9, 12, 13]]) 8 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_6877 s_K5_p_324

theorem s_K5_p_6997 : FcLB (evalCNF [[5, 8], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6996

theorem s_K5_p_6998 : FcLB (evalCNF [[3, 12], [5, 8], [5, 9, 11], [9, 12, 13], [4, 8, 11, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6997

theorem s_K5_p_6999 : FcLB (evalCNF [[3, 12], [5, 8], [9, 12, 13], [1, 5, 9, 11], [4, 8, 11, 13]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_6998

end FcKernel.Certs
