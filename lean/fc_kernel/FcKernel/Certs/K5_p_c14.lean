import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1
import FcKernel.Certs.K5_p_c2
import FcKernel.Certs.K5_p_c3
import FcKernel.Certs.K5_p_c4
import FcKernel.Certs.K5_p_c5
import FcKernel.Certs.K5_p_c6
import FcKernel.Certs.K5_p_c7
import FcKernel.Certs.K5_p_c12
import FcKernel.Certs.K5_p_c13

namespace FcKernel.Certs

theorem s_K5_p_3500 : FcLB (evalCNF [[1, 11], [6, 8], [6, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_92

theorem s_K5_p_3501 : FcLB (evalCNF [[1, 11], [3, 14], [8, 11, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3502 : FcLB (evalCNF [[1, 11], [3, 14], [8, 11, 13, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3501

theorem s_K5_p_3503 : FcLB (evalCNF [[6], [1, 11], [3, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3029

theorem s_K5_p_3504 : FcLB (evalCNF [[3, 14], [6, 8], [6, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_3505 : FcLB (evalCNF [[1], [3, 14], [6, 8], [6, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3504

theorem s_K5_p_3506 : FcLB (evalCNF [[6], [1, 11], [3, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3501

theorem s_K5_p_3507 : FcLB (evalCNF [[1, 11], [6, 8], [6, 13], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_3508 : FcLB (evalCNF [[3], [1, 11], [6, 8], [6, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3507

theorem s_K5_p_3509 : FcLB (evalCNF [[1], [3, 14]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1502

theorem s_K5_p_3510 : FcLB (evalCNF [[1, 11], [3, 14]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3509

theorem s_K5_p_3511 : FcLB (evalCNF [[13], [1, 11], [3, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3510

theorem s_K5_p_3512 : FcLB (evalCNF [[8], [13], [1, 11], [3, 14]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3511

theorem s_K5_p_3513 : FcLB (evalCNF [[1], [3, 14], [6, 13]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3051

theorem s_K5_p_3514 : FcLB (evalCNF [[1, 11], [3, 14], [6, 13]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3513

theorem s_K5_p_3515 : FcLB (evalCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]]) 9 :=
  have hn : isNormCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 1 false = [[11], [3, 14], [6, 8], [6, 13]] := rfl
  have hn0_1 : isNormCNF [[11], [3, 14], [6, 8], [6, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 1 true = [[3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] := rfl
  have hr0_3 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 3 false = [[14], [1, 11], [6, 8], [6, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [1, 11], [6, 8], [6, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 3 true = [[1, 11], [6, 8], [6, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 11], [6, 8], [6, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 6 false = [[8], [13], [1, 11], [3, 14]] := rfl
  have hn0_6 : isNormCNF [[8], [13], [1, 11], [3, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 6 true = [[1, 11], [3, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [3, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 8 false = [[6], [1, 11], [3, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [1, 11], [3, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 8 true = [[1, 11], [3, 14], [6, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [3, 14], [6, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 11 false = [[1], [3, 14], [6, 8], [6, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [3, 14], [6, 8], [6, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 11 true = [[3, 14], [6, 8], [6, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 14], [6, 8], [6, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 13 false = [[6], [1, 11], [3, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [1, 11], [3, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 13 true = [[1, 11], [3, 14], [6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [3, 14], [6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 14 false = [[3], [1, 11], [6, 8], [6, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [1, 11], [6, 8], [6, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] 14 true = [[1, 11], [6, 8], [6, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [6, 8], [6, 13]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 8, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3499)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3499) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3499)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km3 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km3 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3500)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3500) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3500)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km5 hn hn1_8 hr0_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3512 rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km5 hn hn1_13 hr0_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3512 rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3502)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3502) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3502)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km5 hn hn1_13 hr1_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3514 rfl (le_of_ble rfl) s_K5_p_3503)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3503) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3505)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3505) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3505)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3506) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3508)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3516 : FcLB (evalCNF [[1, 11], [3, 14], [6, 13], [0, 6, 8], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3515

theorem s_K5_p_3517 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_457

theorem s_K5_p_3518 : FcLB (evalCNF [[6, 8], [6, 12], [3, 12, 14], [8, 11, 14]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3484 s_K5_p_3517

theorem s_K5_p_3519 : FcLB (evalCNF [[1, 11], [6, 8], [6, 12], [3, 12, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3518

theorem s_K5_p_3520 : FcLB (evalCNF [[1, 11], [6, 12], [0, 6, 8], [3, 12, 14], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3519

theorem s_K5_p_3521 : FcLB (evalCNF [[3, 12], [6, 8], [6, 12, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_449

theorem s_K5_p_3522 : FcLB (evalCNF [[1, 11], [3, 12], [6, 8], [6, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3521

theorem s_K5_p_3523 : FcLB (evalCNF [[1, 11], [3, 12], [6, 12, 13], [8, 11, 13]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3524 : FcLB (evalCNF [[3, 12], [0, 6, 8], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3038

theorem s_K5_p_3525 : FcLB (evalCNF [[11], [3, 12], [0, 6, 8], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3524

theorem s_K5_p_3526 : FcLB (evalCNF [[3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3521

theorem s_K5_p_3527 : FcLB (evalCNF [[3, 12], [6, 8], [8, 13], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_448

theorem s_K5_p_3528 : FcLB (evalCNF [[3, 12], [8, 13], [0, 6, 8], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3527

theorem s_K5_p_3529 : FcLB (evalCNF [[1], [3, 12], [8, 13], [0, 6, 8], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3528

theorem s_K5_p_3530 : FcLB (evalCNF [[1, 11], [0, 6, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1349

theorem s_K5_p_3531 : FcLB (evalCNF [[12], [1, 11], [0, 6, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3530

theorem s_K5_p_3532 : FcLB (evalCNF [[1, 11], [6, 8], [6, 12, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_449

theorem s_K5_p_3533 : FcLB (evalCNF [[1, 11], [0, 6, 8], [6, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3532

theorem s_K5_p_3534 : FcLB (evalCNF [[1, 11], [6, 13], [0, 6, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3507

theorem s_K5_p_3535 : FcLB (evalCNF [[3], [1, 11], [6, 13], [0, 6, 8], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3534

theorem s_K5_p_3536 : FcLB (evalCNF [[3, 12], [6, 8], [6, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3537 : FcLB (evalCNF [[11], [3, 12], [6, 8], [6, 12]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3536

theorem s_K5_p_3538 : FcLB (evalCNF [[3, 12], [6, 8], [6, 12], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3539 : FcLB (evalCNF [[1, 11], [3, 12], [6, 8], [6, 12], [8, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3537 s_K5_p_3538

theorem s_K5_p_3540 : FcLB (evalCNF [[1, 11], [3, 12], [6, 12], [8, 11], [0, 6, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3539

theorem s_K5_p_3541 : FcLB (evalCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]]) 10 :=
  have hn : isNormCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 0 false = [[1, 11], [3, 12], [6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 0 true = [[1, 11], [3, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 11], [3, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 1 false = [[11], [3, 12], [0, 6, 8], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[11], [3, 12], [0, 6, 8], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 1 true = [[3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 3 false = [[12], [1, 11], [0, 6, 8], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [1, 11], [0, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 3 true = [[1, 11], [0, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 11], [0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 6 false = [[0, 8], [1, 11], [3, 12], [12, 13], [8, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 11], [3, 12], [12, 13], [8, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 6 true = [[1, 11], [3, 12], [8, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [3, 12], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 8 false = [[0, 6], [1, 11], [3, 12], [11, 13], [6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 11], [3, 12], [11, 13], [6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 8 true = [[1, 11], [3, 12], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [3, 12], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 11 false = [[1], [3, 12], [8, 13], [0, 6, 8], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1], [3, 12], [8, 13], [0, 6, 8], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 11 true = [[3, 12], [0, 6, 8], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[3, 12], [0, 6, 8], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 12 false = [[3], [1, 11], [6, 13], [0, 6, 8], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [1, 11], [6, 13], [0, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 12 true = [[1, 11], [0, 6, 8], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [0, 6, 8], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 13 false = [[1, 11], [3, 12], [6, 12], [8, 11], [0, 6, 8]] := rfl
  have hn0_13 : isNormCNF [[1, 11], [3, 12], [6, 12], [8, 11], [0, 6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] 13 true = [[1, 11], [3, 12], [0, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [3, 12], [0, 6, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3523)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3522) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3523) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3523)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3526) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3526) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3526) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3526) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3526) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3526)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3525) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3526) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3526)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3533) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3533) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3533) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3535) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3533) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3533)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3531) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3533) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3533)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3535) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1571)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1571) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3540) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1571)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3535) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3069)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3069) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3540) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3069)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3535) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3529)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3529) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3540) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3529)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3535) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3535) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3540) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3535)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3542 : FcLB (evalCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 0 false = [[1, 11], [6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 0 true = [[1, 11], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 11], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 1 false = [[11], [0, 6, 8], [3, 12, 14], [6, 12, 13]] := rfl
  have hn0_1 : isNormCNF [[11], [0, 6, 8], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 1 true = [[0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 3 false = [[1, 11], [12, 14], [0, 6, 8], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[1, 11], [12, 14], [0, 6, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 3 true = [[1, 11], [0, 6, 8], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 11], [0, 6, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 6 false = [[0, 8], [1, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 11], [12, 13], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 6 true = [[1, 11], [3, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 11], [3, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 8 false = [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 11], [3, 12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 8 true = [[1, 11], [3, 12, 14], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 11], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 11 false = [[1], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 11 true = [[0, 6, 8], [3, 12, 14], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 8], [3, 12, 14], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 12 false = [[1, 11], [3, 14], [6, 13], [0, 6, 8], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 11], [3, 14], [6, 13], [0, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 12 true = [[1, 11], [0, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 11], [0, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 13 false = [[1, 11], [6, 12], [0, 6, 8], [3, 12, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 11], [6, 12], [0, 6, 8], [3, 12, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 13 true = [[1, 11], [0, 6, 8], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 11], [0, 6, 8], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 14 false = [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 11, 13, 14]] 14 true = [[1, 11], [0, 6, 8], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 11], [0, 6, 8], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3474) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3477) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3477)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km4 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3496)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3496) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3496)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3493) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3495) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1481) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1481)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3075)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3075) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3075)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3498)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3516)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3516) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3516)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3520) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3541)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3543 : FcLB (evalCNF [[1, 11], [0, 6, 8], [3, 12, 14], [6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3542

theorem s_K5_p_3544 : FcLB (evalCNF [[1, 11], [0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3543

theorem s_K5_p_3545 : FcLB (evalCNF [[6, 8], [6, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1181

theorem s_K5_p_3546 : FcLB (evalCNF [[6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3545

theorem s_K5_p_3547 : FcLB (evalCNF [[1, 10], [6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3546

theorem s_K5_p_3548 : FcLB (evalCNF [[2, 12, 13], [4, 13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3083

theorem s_K5_p_3549 : FcLB (evalCNF [[1, 10], [2, 12, 13], [4, 13, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3548

theorem s_K5_p_3550 : FcLB (evalCNF [[1, 10], [2, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3549

theorem s_K5_p_3551 : FcLB (evalCNF [[1, 10], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3550

theorem s_K5_p_3552 : FcLB (evalCNF [[0, 8], [1, 10], [2, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1410

theorem s_K5_p_3553 : FcLB (evalCNF [[0, 6], [1, 10], [4, 13, 14], [10, 12, 14], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3122

theorem s_K5_p_3554 : FcLB (evalCNF [[6, 8], [6, 13], [4, 8, 13]]) 5 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_90

theorem s_K5_p_3555 : FcLB (evalCNF [[6, 8], [2, 6, 13], [4, 8, 13]]) 6 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3554

theorem s_K5_p_3556 : FcLB (evalCNF [[0, 6, 8], [2, 6, 13], [4, 8, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3555

theorem s_K5_p_3557 : FcLB (evalCNF [[0, 6, 8], [2, 6, 13], [4, 8, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3556

theorem s_K5_p_3558 : FcLB (evalCNF [[0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3557

theorem s_K5_p_3559 : FcLB (evalCNF [[10], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3558

theorem s_K5_p_3560 : FcLB (evalCNF [[0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3546

theorem s_K5_p_3561 : FcLB (evalCNF [[12, 14], [0, 6, 8], [6, 12, 13], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1180 s_K5_p_561

theorem s_K5_p_3562 : FcLB (evalCNF [[12, 14], [0, 6, 8], [6, 12, 13], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3561

theorem s_K5_p_3563 : FcLB (evalCNF [[12, 14], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3562

theorem s_K5_p_3564 : FcLB (evalCNF [[1], [12, 14], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3563

theorem s_K5_p_3565 : FcLB (evalCNF [[1, 10], [6, 8], [6, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3545

theorem s_K5_p_3566 : FcLB (evalCNF [[1, 10], [0, 6, 8], [6, 12, 13], [10, 12, 14], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3565

theorem s_K5_p_3567 : FcLB (evalCNF [[6, 8], [8, 13, 14], [10, 12, 14], [2, 6, 12, 13]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1181

theorem s_K5_p_3568 : FcLB (evalCNF [[1, 10], [6, 8], [8, 13, 14], [10, 12, 14], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3567

theorem s_K5_p_3569 : FcLB (evalCNF [[1, 10], [0, 6, 8], [8, 13, 14], [10, 12, 14], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3568

theorem s_K5_p_3570 : FcLB (evalCNF [[6, 8], [6, 13], [10, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_93

theorem s_K5_p_3571 : FcLB (evalCNF [[1, 10], [6, 8], [6, 13], [10, 14], [8, 13, 14]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_94 s_K5_p_3570

theorem s_K5_p_3572 : FcLB (evalCNF [[1, 10], [6, 8], [6, 13], [10, 14], [4, 8, 13, 14]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3571

theorem s_K5_p_3573 : FcLB (evalCNF [[1, 10], [6, 8], [10, 14], [2, 6, 13], [4, 8, 13, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3572

theorem s_K5_p_3574 : FcLB (evalCNF [[1, 10], [10, 14], [0, 6, 8], [2, 6, 13], [4, 8, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3573

theorem s_K5_p_3575 : FcLB (evalCNF [[6, 8], [6, 12], [8, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3576 : FcLB (evalCNF [[1, 10], [6, 8], [6, 12], [8, 14], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_577 s_K5_p_3575

theorem s_K5_p_3577 : FcLB (evalCNF [[10], [6, 12], [8, 14]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1215

theorem s_K5_p_3578 : FcLB (evalCNF [[1, 10], [6, 12], [8, 14], [10, 12, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_578 s_K5_p_1395 s_K5_p_3577 s_K5_p_1401 s_K5_p_1402

theorem s_K5_p_3579 : FcLB (evalCNF [[1, 10], [6, 12], [8, 14], [0, 6, 8], [10, 12, 14]]) 9 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3576 s_K5_p_3578

theorem s_K5_p_3580 : FcLB (evalCNF [[1, 10], [6, 12], [0, 6, 8], [4, 8, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3579

theorem s_K5_p_3581 : FcLB (evalCNF [[1, 10], [0, 6, 8], [2, 6, 12], [4, 8, 14], [10, 12, 14]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3580

theorem s_K5_p_3582 : FcLB (evalCNF [[6, 8], [8, 13], [10, 12], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_448

theorem s_K5_p_3583 : FcLB (evalCNF [[1, 10], [6, 8], [8, 13], [10, 12], [6, 12, 13]]) 8 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_934 s_K5_p_3582

theorem s_K5_p_3584 : FcLB (evalCNF [[1, 10], [6, 8], [10, 12], [4, 8, 13], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3583

theorem s_K5_p_3585 : FcLB (evalCNF [[1, 10], [6, 8], [10, 12], [4, 8, 13], [2, 6, 12, 13]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3584

theorem s_K5_p_3586 : FcLB (evalCNF [[1, 10], [10, 12], [0, 6, 8], [4, 8, 13], [2, 6, 12, 13]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3585

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3587 : FcLB (evalCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]]) 13 :=
  have hn : isNormCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 0 false = [[1, 10], [6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 0 true = [[1, 10], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 1 false = [[10], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 1 true = [[0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 2 false = [[1, 10], [0, 6, 8], [6, 12, 13], [10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[1, 10], [0, 6, 8], [6, 12, 13], [10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 2 true = [[1, 10], [0, 6, 8], [10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[1, 10], [0, 6, 8], [10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 4 false = [[1, 10], [0, 6, 8], [8, 13, 14], [10, 12, 14], [2, 6, 12, 13]] := rfl
  have hn0_4 : isNormCNF [[1, 10], [0, 6, 8], [8, 13, 14], [10, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr1_4 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 4 true = [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13]] := rfl
  have hn1_4 : isNormCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 6 false = [[0, 8], [1, 10], [2, 12, 13], [10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 10], [2, 12, 13], [10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 6 true = [[1, 10], [10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 8 false = [[0, 6], [1, 10], [4, 13, 14], [10, 12, 14], [2, 6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 10], [4, 13, 14], [10, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 8 true = [[1, 10], [10, 12, 14], [2, 6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [10, 12, 14], [2, 6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 10 false = [[1], [12, 14], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1], [12, 14], [0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 10 true = [[0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [2, 6, 12, 13], [4, 8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 12 false = [[1, 10], [10, 14], [0, 6, 8], [2, 6, 13], [4, 8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 10], [10, 14], [0, 6, 8], [2, 6, 13], [4, 8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 12 true = [[1, 10], [0, 6, 8], [4, 8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [0, 6, 8], [4, 8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 13 false = [[1, 10], [0, 6, 8], [2, 6, 12], [4, 8, 14], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[1, 10], [0, 6, 8], [2, 6, 12], [4, 8, 14], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 13 true = [[1, 10], [0, 6, 8], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [0, 6, 8], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 14 false = [[1, 10], [10, 12], [0, 6, 8], [4, 8, 13], [2, 6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 10], [10, 12], [0, 6, 8], [4, 8, 13], [2, 6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [0, 6, 8], [10, 12, 14], [2, 6, 12, 13], [4, 8, 13, 14]] 14 true = [[1, 10], [0, 6, 8], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [0, 6, 8], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 4, 6, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3551)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3547) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3551) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3551)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3559) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3560) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3560)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3566) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3566)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3569)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3569) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3569) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3552) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3552)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3553) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3553)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3564) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3564)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3574) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3574)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3581) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3586) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3581)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3588 : FcLB (evalCNF [[1, 10], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3587

theorem s_K5_p_3589 : FcLB (evalCNF [[6, 8], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3456

theorem s_K5_p_3590 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3589

theorem s_K5_p_3591 : FcLB (evalCNF [[6, 8], [10, 11], [10, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3455

theorem s_K5_p_3592 : FcLB (evalCNF [[6, 8], [1, 10, 11], [10, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3591

theorem s_K5_p_3593 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [10, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3592

theorem s_K5_p_3594 : FcLB (evalCNF [[6, 8], [10, 11], [6, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_477

theorem s_K5_p_3595 : FcLB (evalCNF [[6, 8], [10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3594

theorem s_K5_p_3596 : FcLB (evalCNF [[6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3595

theorem s_K5_p_3597 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3596

theorem s_K5_p_3598 : FcLB (evalCNF [[6, 8], [6, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_97

theorem s_K5_p_3599 : FcLB (evalCNF [[6, 8], [6, 13], [3, 10, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3499

theorem s_K5_p_3600 : FcLB (evalCNF [[1, 10], [6, 8], [6, 13], [3, 10, 14], [8, 13, 14]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3571

theorem s_K5_p_3601 : FcLB (evalCNF [[6, 8], [6, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_97

theorem s_K5_p_3602 : FcLB (evalCNF [[6, 8], [6, 13], [1, 10, 11], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3500

theorem s_K5_p_3603 : FcLB (evalCNF [[6, 8], [6, 13], [10, 11], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_3604 : FcLB (evalCNF [[3, 10], [6, 8], [6, 13], [10, 11], [8, 11, 13]]) 8 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_96 s_K5_p_3603

theorem s_K5_p_3605 : FcLB (evalCNF [[3, 10], [6, 8], [6, 13], [1, 10, 11], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3604

theorem s_K5_p_3606 : FcLB (evalCNF [[10, 11], [3, 10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_3607 : FcLB (evalCNF [[1, 10, 11], [3, 10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3606

theorem s_K5_p_3608 : FcLB (evalCNF [[6], [1, 10, 11], [3, 10, 14], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3607

theorem s_K5_p_3609 : FcLB (evalCNF [[1, 10, 11], [3, 10, 14], [8, 11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1730

theorem s_K5_p_3610 : FcLB (evalCNF [[6], [1, 10, 11], [3, 10, 14], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1730

theorem s_K5_p_3611 : FcLB (evalCNF [[10, 11], [11, 14], [3, 10, 14]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_3612 : FcLB (evalCNF [[11, 14], [1, 10, 11], [3, 10, 14]]) 6 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3611

theorem s_K5_p_3613 : FcLB (evalCNF [[6], [11, 14], [1, 10, 11], [3, 10, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3612

theorem s_K5_p_3614 : FcLB (evalCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]]) 11 :=
  have hn : isNormCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 1 false = [[6, 8], [6, 13], [10, 11], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hr1_1 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 1 true = [[6, 8], [6, 13], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[6, 8], [6, 13], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 3 false = [[6, 8], [6, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[6, 8], [6, 13], [10, 14], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 3 true = [[6, 8], [6, 13], [1, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[6, 8], [6, 13], [1, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 6 false = [[8], [13], [1, 10, 11], [3, 10, 14]] := rfl
  have hn0_6 : isNormCNF [[8], [13], [1, 10, 11], [3, 10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 6 true = [[1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 8 false = [[6], [1, 10, 11], [3, 10, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [1, 10, 11], [3, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 8 true = [[6, 13], [1, 10, 11], [3, 10, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 13], [1, 10, 11], [3, 10, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 10 false = [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [3, 14], [6, 8], [6, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 10 true = [[6, 8], [6, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 8], [6, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 11 false = [[1, 10], [6, 8], [6, 13], [3, 10, 14], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [6, 8], [6, 13], [3, 10, 14], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 11 true = [[6, 8], [6, 13], [3, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 8], [6, 13], [3, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 13 false = [[6], [1, 10, 11], [3, 10, 14], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [1, 10, 11], [3, 10, 14], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 13 true = [[6, 8], [1, 10, 11], [3, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 8], [1, 10, 11], [3, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 14 false = [[3, 10], [6, 8], [6, 13], [1, 10, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[3, 10], [6, 8], [6, 13], [1, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [8, 11, 13, 14]] 14 true = [[6, 8], [6, 13], [1, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 8], [6, 13], [1, 10, 11]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3598) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3599) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3599)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3602) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3602) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3602) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3602) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3602) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3601) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3602) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_6 hr0_6 hr1_8 hr1_6 rfl (Or.inr ⟨rfl, hn1_8, rfl⟩) (Or.inr ⟨rfl, hn0_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3607) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3609) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3609) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3609) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3610) (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := false) hn hn1_6 hr0_6 hr1_13 hr1_6 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn0_6, rfl⟩) rfl (le_of_ble rfl) s_K5_p_1730) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3609) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3609) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3609)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3610) (fg_km9' (dx := 2) (dy := 2) (cv := false) (dv := false) hn hn0_8 hr1_8 hr1_13 hr0_8 rfl (Or.inr ⟨rfl, hn1_13, rfl⟩) (Or.inr ⟨rfl, hn1_8, rfl⟩) rfl (le_of_ble rfl) s_K5_p_3613)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3608) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3610) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3515) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3515)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3610) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3600)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3600) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3600)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3610) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3610) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3605)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3615 : FcLB (evalCNF [[6, 8], [6, 13], [1, 10, 11], [3, 10, 14], [4, 8, 11, 13, 14]]) 12 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3614

theorem s_K5_p_3616 : FcLB (evalCNF [[6, 8], [1, 10, 11], [2, 6, 13], [3, 10, 14], [4, 8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3615

theorem s_K5_p_3617 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [2, 6, 13], [3, 10, 14], [4, 8, 11, 13, 14]]) 14 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3616

theorem s_K5_p_3618 : FcLB (evalCNF [[6, 8], [10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_471

theorem s_K5_p_3619 : FcLB (evalCNF [[6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3618

theorem s_K5_p_3620 : FcLB (evalCNF [[1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1434

theorem s_K5_p_3621 : FcLB (evalCNF [[0, 6], [10, 11], [11, 14], [2, 6, 12], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3134

theorem s_K5_p_3622 : FcLB (evalCNF [[0, 6], [11, 14], [1, 10, 11], [2, 6, 12], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3621

theorem s_K5_p_3623 : FcLB (evalCNF [[10, 11], [0, 6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3618

theorem s_K5_p_3624 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11, 14], [10, 12, 14]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3484 s_K5_p_3517

theorem s_K5_p_3625 : FcLB (evalCNF [[6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3624

theorem s_K5_p_3626 : FcLB (evalCNF [[0, 6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3625

theorem s_K5_p_3627 : FcLB (evalCNF [[11], [6, 8], [12, 14]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1179

theorem s_K5_p_3628 : FcLB (evalCNF [[1, 11], [6, 8], [12, 14], [8, 11, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_K5_p_850 s_K5_p_1440 s_K5_p_3627 s_K5_p_1442 s_K5_p_1446

theorem s_K5_p_3629 : FcLB (evalCNF [[1, 11], [6, 8], [12, 14], [2, 6, 12], [8, 11, 14]]) 9 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3485 s_K5_p_3628

theorem s_K5_p_3630 : FcLB (evalCNF [[1, 11], [12, 14], [0, 6, 8], [2, 6, 12], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3629

theorem s_K5_p_3631 : FcLB (evalCNF [[1, 10], [8, 14], [0, 6, 8], [2, 6, 12], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3579

theorem s_K5_p_3632 : FcLB (evalCNF [[6, 8], [6, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_471

theorem s_K5_p_3633 : FcLB (evalCNF [[6, 12], [0, 6, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3632

theorem s_K5_p_3634 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1451

theorem s_K5_p_3635 : FcLB (evalCNF [[6, 8], [10, 11], [10, 14], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_3636 : FcLB (evalCNF [[2, 6], [6, 8], [10, 11], [10, 14], [8, 11, 14]]) 8 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_95 s_K5_p_3635

theorem s_K5_p_3637 : FcLB (evalCNF [[2, 6], [6, 8], [10, 14], [1, 10, 11], [8, 11, 14]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3636

theorem s_K5_p_3638 : FcLB (evalCNF [[2, 6], [10, 14], [0, 6, 8], [1, 10, 11], [8, 11, 14]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3637

theorem s_K5_p_3639 : FcLB (evalCNF [[6, 8], [8, 11], [10, 11], [10, 12], [2, 6, 12]]) 8 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_470

theorem s_K5_p_3640 : FcLB (evalCNF [[6, 8], [8, 11], [10, 12], [1, 10, 11], [2, 6, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3639

theorem s_K5_p_3641 : FcLB (evalCNF [[8, 11], [10, 12], [0, 6, 8], [1, 10, 11], [2, 6, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3640

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3642 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]]) 12 :=
  have hn : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 0 false = [[6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 0 true = [[1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 1 false = [[10, 11], [0, 6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 1 true = [[0, 6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [2, 6, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 2 false = [[6, 12], [0, 6, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_2 : isNormCNF [[6, 12], [0, 6, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 2 true = [[0, 6, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 8], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 6 false = [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [2, 12], [1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 6 true = [[1, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 8 false = [[0, 6], [11, 14], [1, 10, 11], [2, 6, 12], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [11, 14], [1, 10, 11], [2, 6, 12], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 8 true = [[1, 10, 11], [2, 6, 12], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10, 11], [2, 6, 12], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 10 false = [[1, 11], [12, 14], [0, 6, 8], [2, 6, 12], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [12, 14], [0, 6, 8], [2, 6, 12], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 10 true = [[0, 6, 8], [2, 6, 12], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [2, 6, 12], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 11 false = [[1, 10], [8, 14], [0, 6, 8], [2, 6, 12], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [8, 14], [0, 6, 8], [2, 6, 12], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 11 true = [[0, 6, 8], [2, 6, 12], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 8], [2, 6, 12], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 12 false = [[2, 6], [10, 14], [0, 6, 8], [1, 10, 11], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[2, 6], [10, 14], [0, 6, 8], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 12 true = [[0, 6, 8], [1, 10, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 14 false = [[8, 11], [10, 12], [0, 6, 8], [1, 10, 11], [2, 6, 12]] := rfl
  have hn0_14 : isNormCNF [[8, 11], [10, 12], [0, 6, 8], [1, 10, 11], [2, 6, 12]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [8, 11, 14], [10, 12, 14]] 14 true = [[0, 6, 8], [1, 10, 11], [2, 6, 12]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 6, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3620)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3619) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3620) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3620)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3623) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3626) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3626)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3634) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3634) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3634) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3634) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn0_12 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3634) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3638)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3633) (fg_km1_d2 hn hn0_14 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3634) (fg_km1_d2 hn hn1_14 hr1_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3634)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3638) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1460)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1460) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3641) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1460)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3638) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3622)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3622) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3641) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3622)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3638) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3630) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3641) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3630)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3638) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3631)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3631) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3641) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3631)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3638) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3638) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3641) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3638)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3643 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [10, 12, 14], [4, 8, 11, 14]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3642

theorem s_K5_p_3644 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [3, 10, 12, 14], [4, 8, 11, 14]]) 14 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3643

theorem s_K5_p_3645 : FcLB (evalCNF [[6, 8], [10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_472

theorem s_K5_p_3646 : FcLB (evalCNF [[6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3645

theorem s_K5_p_3647 : FcLB (evalCNF [[10, 11], [10, 12], [6, 12, 13], [8, 11, 13]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_1461 s_K5_p_1462

theorem s_K5_p_3648 : FcLB (evalCNF [[10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3647

theorem s_K5_p_3649 : FcLB (evalCNF [[1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3648

theorem s_K5_p_3650 : FcLB (evalCNF [[0, 8], [12, 13], [1, 10, 11], [3, 10, 12], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1771

theorem s_K5_p_3651 : FcLB (evalCNF [[0, 6], [11, 13], [1, 10, 11], [3, 10, 12], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3142

theorem s_K5_p_3652 : FcLB (evalCNF [[10, 11], [0, 6, 8], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3645

theorem s_K5_p_3653 : FcLB (evalCNF [[0, 6, 8], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3526

theorem s_K5_p_3654 : FcLB (evalCNF [[1, 10], [6, 8], [8, 13], [3, 10, 12], [6, 12, 13]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3583

theorem s_K5_p_3655 : FcLB (evalCNF [[1, 10], [8, 13], [0, 6, 8], [3, 10, 12], [6, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3654

theorem s_K5_p_3656 : FcLB (evalCNF [[6, 8], [10, 12], [1, 10, 11], [6, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_472

theorem s_K5_p_3657 : FcLB (evalCNF [[10, 12], [0, 6, 8], [1, 10, 11], [6, 12, 13], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3656

theorem s_K5_p_3658 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [6, 12, 13], [8, 11, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3533

theorem s_K5_p_3659 : FcLB (evalCNF [[3, 10], [6, 13], [0, 6, 8], [1, 10, 11], [8, 11, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3605

theorem s_K5_p_3660 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11], [10, 11], [3, 10, 12]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_470

theorem s_K5_p_3661 : FcLB (evalCNF [[6, 8], [6, 12], [8, 11], [1, 10, 11], [3, 10, 12]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3660

theorem s_K5_p_3662 : FcLB (evalCNF [[6, 12], [8, 11], [0, 6, 8], [1, 10, 11], [3, 10, 12]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3661

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3663 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]]) 12 :=
  have hn : isNormCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 0 false = [[6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 0 true = [[1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 1 false = [[10, 11], [0, 6, 8], [3, 10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 6, 8], [3, 10, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 1 true = [[0, 6, 8], [3, 10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [3, 10, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 3 false = [[10, 12], [0, 6, 8], [1, 10, 11], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_3 : isNormCNF [[10, 12], [0, 6, 8], [1, 10, 11], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 3 true = [[0, 6, 8], [1, 10, 11], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 10, 11], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 6 false = [[0, 8], [12, 13], [1, 10, 11], [3, 10, 12], [8, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [12, 13], [1, 10, 11], [3, 10, 12], [8, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 6 true = [[1, 10, 11], [3, 10, 12], [8, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [3, 10, 12], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 8 false = [[0, 6], [11, 13], [1, 10, 11], [3, 10, 12], [6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [11, 13], [1, 10, 11], [3, 10, 12], [6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 8 true = [[1, 10, 11], [3, 10, 12], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 10, 11], [3, 10, 12], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 10 false = [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [3, 12], [0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 10 true = [[0, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 11 false = [[1, 10], [8, 13], [0, 6, 8], [3, 10, 12], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [8, 13], [0, 6, 8], [3, 10, 12], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 11 true = [[0, 6, 8], [3, 10, 12], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 8], [3, 10, 12], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 12 false = [[3, 10], [6, 13], [0, 6, 8], [1, 10, 11], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[3, 10], [6, 13], [0, 6, 8], [1, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 12 true = [[0, 6, 8], [1, 10, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 13 false = [[6, 12], [8, 11], [0, 6, 8], [1, 10, 11], [3, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [8, 11], [0, 6, 8], [1, 10, 11], [3, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [8, 11, 13]] 13 true = [[0, 6, 8], [1, 10, 11], [3, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3649)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3646) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3649) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3649)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3653)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3652) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3653) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3653)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3658) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3658) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3658) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3658) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3658) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3659)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3657) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3658) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3658)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3659) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3650)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3650) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3662) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3650)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3659) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3651) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3662) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3651)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3659) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3541) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3662) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3541)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3659) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3655)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3655) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3662) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3655)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3659) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3659) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3662) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3659)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3664 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [6, 12, 13], [4, 8, 11, 13]]) 13 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3663

theorem s_K5_p_3665 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [2, 6, 12, 13], [4, 8, 11, 13]]) 14 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3664

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3666 : FcLB (evalCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]]) 16 :=
  have hn : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 0 false = [[6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 0 true = [[1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 1 false = [[10, 11], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[10, 11], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 1 true = [[0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_2 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 2 false = [[0, 6, 8], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_2 : isNormCNF [[0, 6, 8], [1, 10, 11], [6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_2 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 2 true = [[0, 6, 8], [1, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_2 : isNormCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 3 false = [[0, 6, 8], [1, 10, 11], [10, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_3 : isNormCNF [[0, 6, 8], [1, 10, 11], [10, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_3 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 3 true = [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_4 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 4 false = [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_4 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_4 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 4 true = [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_4 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 6 false = [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 10, 11], [2, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 6 true = [[1, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 10, 11], [3, 10, 12, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 8 false = [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 8 true = [[1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 10 false = [[1, 11], [0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [0, 6, 8], [3, 12, 14], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 10 true = [[0, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[0, 6, 8], [2, 6, 12, 13], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 11 false = [[1, 10], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 11 true = [[0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[0, 6, 8], [2, 6, 12, 13], [3, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 12 false = [[0, 6, 8], [1, 10, 11], [2, 6, 13], [3, 10, 14], [4, 8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 13], [3, 10, 14], [4, 8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 12 true = [[0, 6, 8], [1, 10, 11], [4, 8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[0, 6, 8], [1, 10, 11], [4, 8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 13 false = [[0, 6, 8], [1, 10, 11], [2, 6, 12], [3, 10, 12, 14], [4, 8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12], [3, 10, 12, 14], [4, 8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 13 true = [[0, 6, 8], [1, 10, 11], [3, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 14 false = [[0, 6, 8], [1, 10, 11], [3, 10, 12], [2, 6, 12, 13], [4, 8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[0, 6, 8], [1, 10, 11], [3, 10, 12], [2, 6, 12, 13], [4, 8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13], [3, 10, 12, 14], [4, 8, 11, 13, 14]] 14 true = [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[0, 6, 8], [1, 10, 11], [2, 6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 6, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_11 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_11 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3462)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3458) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3462) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3462)) forall_mem_nil))))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3466) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3472) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3472)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km3 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km4 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km3 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3590)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km4 hn hn1_2 hr1_2 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d1 hn hr0_2 rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km4 hn hn1_2 hr1_2 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km1_d2 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3590) (fg_km2_d2 hn hn1_2 hr1_2 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_2 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3590)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km3 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_K5_p_3593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km3 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km4 hn hn1_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km3 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3593) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3593) (fg_km2_d2 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km3 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km3 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km4 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d2 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km3 hn hn1_12 hr0_4 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km4 hn hn1_4 hr1_4 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3597) (fg_km1_d1 hn hr0_4 rfl (le_of_ble rfl) s_K5_p_3597) (fg_km2_d2 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km4 hn hn1_4 hr1_4 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3464)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3464) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3464)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3465)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3465) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3465)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3544)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3544) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3544)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3588) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3588)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3617)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3617) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3617)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3644) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3665) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3644)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3667 : FcLB (evalCNF [[6, 8], [9, 11], [12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_857

theorem s_K5_p_3668 : FcLB (evalCNF [[6, 8], [9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3667

theorem s_K5_p_3669 : FcLB (evalCNF [[6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3473

theorem s_K5_p_3670 : FcLB (evalCNF [[6, 8], [1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3668 s_K5_p_3669

theorem s_K5_p_3671 : FcLB (evalCNF [[9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1288

theorem s_K5_p_3672 : FcLB (evalCNF [[1, 9, 11], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3671

theorem s_K5_p_3673 : FcLB (evalCNF [[9, 11], [0, 6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3668 s_K5_p_3671

theorem s_K5_p_3674 : FcLB (evalCNF [[0, 6, 8], [3, 12, 14], [6, 9, 12, 13], [8, 11, 13, 14]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3669

theorem s_K5_p_3675 : FcLB (evalCNF [[6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3467

theorem s_K5_p_3676 : FcLB (evalCNF [[1, 9], [6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3675

theorem s_K5_p_3677 : FcLB (evalCNF [[3, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3475

theorem s_K5_p_3678 : FcLB (evalCNF [[1, 9], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3677

theorem s_K5_p_3679 : FcLB (evalCNF [[6, 8], [12, 14], [8, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3680 : FcLB (evalCNF [[9], [6, 8], [12, 14], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3679

theorem s_K5_p_3681 : FcLB (evalCNF [[6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1180

theorem s_K5_p_3682 : FcLB (evalCNF [[1, 9], [12, 14], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3683 : FcLB (evalCNF [[8], [1, 9], [12, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3682

theorem s_K5_p_3684 : FcLB (evalCNF [[1], [12, 14], [8, 13, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1169

theorem s_K5_p_3685 : FcLB (evalCNF [[1, 9], [12, 14], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3684

theorem s_K5_p_3686 : FcLB (evalCNF [[1, 9], [12, 14], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3254

theorem s_K5_p_3687 : FcLB (evalCNF [[1, 9], [6, 8], [6, 9, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3688 : FcLB (evalCNF [[14], [1, 9], [6, 8], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3687

theorem s_K5_p_3689 : FcLB (evalCNF [[6, 8], [8, 14], [12, 14], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3690 : FcLB (evalCNF [[1, 9], [6, 8], [8, 14], [12, 14], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_852 s_K5_p_3689

theorem s_K5_p_3691 : FcLB (evalCNF [[1, 9], [6, 8], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3692 : FcLB (evalCNF [[1, 9], [6, 8], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3691

theorem s_K5_p_3693 : FcLB (evalCNF [[1], [12, 14], [13, 14]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1024

theorem s_K5_p_3694 : FcLB (evalCNF [[1, 9], [12, 14], [13, 14]]) 4 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3693

theorem s_K5_p_3695 : FcLB (evalCNF [[6], [1, 9], [12, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3694

theorem s_K5_p_3696 : FcLB (evalCNF [[1], [6, 8], [8, 13, 14]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1176

theorem s_K5_p_3697 : FcLB (evalCNF [[1, 9], [6, 8], [8, 13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3696

theorem s_K5_p_3698 : FcLB (evalCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 1 false = [[9], [6, 8], [12, 14], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [6, 8], [12, 14], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 1 true = [[6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 6 false = [[8], [1, 9], [12, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [1, 9], [12, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 6 true = [[1, 9], [12, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [12, 14], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 8 false = [[6], [1, 9], [12, 14], [13, 14]] := rfl
  have hn0_8 : isNormCNF [[6], [1, 9], [12, 14], [13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 8 true = [[1, 9], [12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 9 false = [[1], [6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [6, 8], [12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 9 true = [[6, 8], [12, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[6, 8], [12, 14], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 12 false = [[14], [1, 9], [6, 8], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[14], [1, 9], [6, 8], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 12 true = [[1, 9], [6, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [6, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 13 false = [[1, 9], [6, 8], [8, 14], [12, 14], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [6, 8], [8, 14], [12, 14], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 13 true = [[1, 9], [6, 8], [12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [6, 8], [12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 14 false = [[12], [1, 9], [6, 8], [8, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [1, 9], [6, 8], [8, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [6, 8], [12, 14], [8, 13, 14], [6, 9, 12, 13]] 14 true = [[1, 9], [6, 8], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [6, 8], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3681) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3681) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3681) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3681) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3681) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3681)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3680) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3681) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3681)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km5 hn hn0_8 hr1_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3685 rfl (le_of_ble rfl) s_K5_p_3683) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km5 hn hn1_12 hr1_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3685 rfl (le_of_ble rfl) s_K5_p_3683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km4 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3683) (fg_km5 hn hn0_14 hr1_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3685 rfl (le_of_ble rfl) s_K5_p_3683) (fg_km2_d2 hn hn1_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3692)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3686) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km5 hn hn1_12 hr0_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3695 rfl (le_of_ble rfl) s_K5_p_3686) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3686) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3686)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3686) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3686)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3695 rfl (le_of_ble rfl) s_K5_p_3686) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3692) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3686) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3686)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3478)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km3 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3478) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3692)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3688) (fg_km5 hn hn0_14 hr1_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3697 rfl (le_of_ble rfl) s_K5_p_3688) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3692)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3690) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3692)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3699 : FcLB (evalCNF [[1, 9], [12, 14], [0, 6, 8], [8, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3698

theorem s_K5_p_3700 : FcLB (evalCNF [[6, 8], [8, 13, 14], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_207

theorem s_K5_p_3701 : FcLB (evalCNF [[1, 9], [6, 8], [8, 13, 14], [6, 9, 12, 13]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3700

theorem s_K5_p_3702 : FcLB (evalCNF [[1, 9], [0, 6, 8], [8, 13, 14], [6, 9, 12, 13]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3701

theorem s_K5_p_3703 : FcLB (evalCNF [[0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3675

theorem s_K5_p_3704 : FcLB (evalCNF [[3, 14], [6, 8], [6, 9, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_207

theorem s_K5_p_3705 : FcLB (evalCNF [[1, 9], [3, 14], [6, 8], [6, 9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3704

theorem s_K5_p_3706 : FcLB (evalCNF [[1, 9], [3, 14], [6, 9, 13], [8, 13, 14]]) 7 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3707 : FcLB (evalCNF [[3, 14], [0, 6, 8], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1489

theorem s_K5_p_3708 : FcLB (evalCNF [[9], [3, 14], [0, 6, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3707

theorem s_K5_p_3709 : FcLB (evalCNF [[3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3704

theorem s_K5_p_3710 : FcLB (evalCNF [[3, 14], [6, 13], [0, 6, 8], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3504

theorem s_K5_p_3711 : FcLB (evalCNF [[1], [3, 14], [6, 13], [0, 6, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3710

theorem s_K5_p_3712 : FcLB (evalCNF [[1, 9], [0, 6, 8], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3163

theorem s_K5_p_3713 : FcLB (evalCNF [[14], [1, 9], [0, 6, 8], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3712

theorem s_K5_p_3714 : FcLB (evalCNF [[1, 9], [6, 8], [6, 9, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_207

theorem s_K5_p_3715 : FcLB (evalCNF [[1, 9], [0, 6, 8], [6, 9, 13], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3714

theorem s_K5_p_3716 : FcLB (evalCNF [[1, 9], [6, 8], [8, 13], [6, 9, 13]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_935

theorem s_K5_p_3717 : FcLB (evalCNF [[1, 9], [8, 13], [0, 6, 8], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3716

theorem s_K5_p_3718 : FcLB (evalCNF [[3], [1, 9], [8, 13], [0, 6, 8], [6, 9, 13]]) 8 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3717

theorem s_K5_p_3719 : FcLB (evalCNF [[3, 14], [6, 8], [8, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3720 : FcLB (evalCNF [[9], [3, 14], [6, 8], [8, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3719

theorem s_K5_p_3721 : FcLB (evalCNF [[3, 14], [6, 8], [6, 9], [8, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3722 : FcLB (evalCNF [[1, 9], [3, 14], [6, 8], [6, 9], [8, 14]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3720 s_K5_p_3721

theorem s_K5_p_3723 : FcLB (evalCNF [[1, 9], [3, 14], [6, 9], [8, 14], [0, 6, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3722

theorem s_K5_p_3724 : FcLB (evalCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]]) 10 :=
  have hn : isNormCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 0 false = [[1, 9], [3, 14], [6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 0 true = [[1, 9], [3, 14], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [3, 14], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 1 false = [[9], [3, 14], [0, 6, 8], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [3, 14], [0, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 1 true = [[3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_1 : isNormCNF [[3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 3 false = [[14], [1, 9], [0, 6, 8], [6, 9, 13]] := rfl
  have hn0_3 : isNormCNF [[14], [1, 9], [0, 6, 8], [6, 9, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 3 true = [[1, 9], [0, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 6 false = [[0, 8], [1, 9], [3, 14], [9, 13], [8, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 9], [3, 14], [9, 13], [8, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 6 true = [[1, 9], [3, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [3, 14], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 8 false = [[0, 6], [1, 9], [3, 14], [13, 14], [6, 9, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 9], [3, 14], [13, 14], [6, 9, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 8 true = [[1, 9], [3, 14], [6, 9, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 14], [6, 9, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 9 false = [[1], [3, 14], [6, 13], [0, 6, 8], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [3, 14], [6, 13], [0, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 9 true = [[3, 14], [0, 6, 8], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[3, 14], [0, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 13 false = [[1, 9], [3, 14], [6, 9], [8, 14], [0, 6, 8]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [3, 14], [6, 9], [8, 14], [0, 6, 8]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 13 true = [[1, 9], [3, 14], [0, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [3, 14], [0, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 14 false = [[3], [1, 9], [8, 13], [0, 6, 8], [6, 9, 13]] := rfl
  have hn0_14 : isNormCNF [[3], [1, 9], [8, 13], [0, 6, 8], [6, 9, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] 14 true = [[1, 9], [0, 6, 8], [6, 9, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [0, 6, 8], [6, 9, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 9, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3705) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3706) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3706)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3709) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3709) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3709) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3709) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3709) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3708) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3709) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3709)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3715) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3715) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3715) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3715) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3715)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3713) (fg_km4 hn hn0_3 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3718) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3715) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3715)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3723) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1511)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1511) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3718) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1511)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3723) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3191)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3191) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3718) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3191)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3723) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3711) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3718) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3711)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3723) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3723) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3718) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3723)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3725 : FcLB (evalCNF [[6, 8], [8, 14], [6, 9, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_105

theorem s_K5_p_3726 : FcLB (evalCNF [[6, 8], [8, 14], [3, 12, 14], [6, 9, 12]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3689 s_K5_p_3725

theorem s_K5_p_3727 : FcLB (evalCNF [[1, 9], [6, 8], [8, 14], [3, 12, 14], [6, 9, 12]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3726

theorem s_K5_p_3728 : FcLB (evalCNF [[1, 9], [8, 14], [0, 6, 8], [3, 12, 14], [6, 9, 12]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3727

theorem s_K5_p_3729 : FcLB (evalCNF [[3, 12], [6, 8], [8, 13], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_936

theorem s_K5_p_3730 : FcLB (evalCNF [[1, 9], [6, 8], [8, 13], [6, 9, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_936

theorem s_K5_p_3731 : FcLB (evalCNF [[8], [1, 9], [3, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1482

theorem s_K5_p_3732 : FcLB (evalCNF [[1, 9], [3, 12], [6, 9, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_3733 : FcLB (evalCNF [[1, 9], [3, 12], [6, 9, 12, 13]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3732

theorem s_K5_p_3734 : FcLB (evalCNF [[1], [3, 12], [6, 8], [8, 13], [6, 12, 13]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3527

theorem s_K5_p_3735 : FcLB (evalCNF [[3], [1, 9], [6, 8], [8, 13], [6, 9, 13]]) 7 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3716

theorem s_K5_p_3736 : FcLB (evalCNF [[8], [1, 9], [3, 12], [6, 9, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3732

theorem s_K5_p_3737 : FcLB (evalCNF [[1], [3, 12], [8, 13]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1515

theorem s_K5_p_3738 : FcLB (evalCNF [[1, 9], [3, 12], [8, 13]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3737

theorem s_K5_p_3739 : FcLB (evalCNF [[1], [3, 12]]) 2 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3221

theorem s_K5_p_3740 : FcLB (evalCNF [[1, 9], [3, 12]]) 3 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3739

theorem s_K5_p_3741 : FcLB (evalCNF [[13], [1, 9], [3, 12]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3740

theorem s_K5_p_3742 : FcLB (evalCNF [[6], [13], [1, 9], [3, 12]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3741

theorem s_K5_p_3743 : FcLB (evalCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]]) 9 :=
  have hn : isNormCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 1 false = [[9], [3, 12], [6, 8], [8, 13]] := rfl
  have hn0_1 : isNormCNF [[9], [3, 12], [6, 8], [8, 13]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 1 true = [[3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] := rfl
  have hr0_3 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 3 false = [[12], [1, 9], [6, 8], [8, 13]] := rfl
  have hn0_3 : isNormCNF [[12], [1, 9], [6, 8], [8, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 3 true = [[1, 9], [6, 8], [8, 13], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [6, 8], [8, 13], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 6 false = [[8], [1, 9], [3, 12], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[8], [1, 9], [3, 12], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 6 true = [[1, 9], [3, 12], [8, 13]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [3, 12], [8, 13]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 8 false = [[6], [13], [1, 9], [3, 12]] := rfl
  have hn0_8 : isNormCNF [[6], [13], [1, 9], [3, 12]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 8 true = [[1, 9], [3, 12], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 12], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 9 false = [[1], [3, 12], [6, 8], [8, 13], [6, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[1], [3, 12], [6, 8], [8, 13], [6, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 9 true = [[3, 12], [6, 8], [8, 13]] := rfl
  have hn1_9 : isNormCNF [[3, 12], [6, 8], [8, 13]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 12 false = [[3], [1, 9], [6, 8], [8, 13], [6, 9, 13]] := rfl
  have hn0_12 : isNormCNF [[3], [1, 9], [6, 8], [8, 13], [6, 9, 13]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 12 true = [[1, 9], [6, 8], [8, 13]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [6, 8], [8, 13]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 13 false = [[8], [1, 9], [3, 12], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[8], [1, 9], [3, 12], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [3, 12], [6, 8], [8, 13], [6, 9, 12, 13]] 13 true = [[1, 9], [3, 12], [6, 8]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [3, 12], [6, 8]] = true := rfl
  cnf_first_gate (vs := [1, 3, 6, 8, 9, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3729)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3733) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3729)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3736) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3729) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3729)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km3 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3730)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3733) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3730)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km3 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3730)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km4 hn hn0_3 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d1 hn hr1_3 rfl (le_of_ble rfl) s_K5_p_3730)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3736) (fg_km3 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3730) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3730)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km5 hn hn0_8 hr1_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3738 rfl (le_of_ble rfl) s_K5_p_3731) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3733)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km4 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km4 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3731) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3736) (fg_km5 hn hn1_13 hr1_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3738 rfl (le_of_ble rfl) s_K5_p_3731)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km4 hn hn0_8 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3733) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3733)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km4 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3733) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3733)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3736) (fg_km5 hn hn1_13 hr0_8 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3742 rfl (le_of_ble rfl) s_K5_p_3733) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3733) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3733)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3734)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3734) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3736) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3734)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3735) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3736) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3735)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3744 : FcLB (evalCNF [[1, 9], [3, 12], [8, 13], [0, 6, 8], [6, 9, 12, 13]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3743

set_option maxHeartbeats 4000000 in
theorem s_K5_p_3745 : FcLB (evalCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]]) 12 :=
  have hn : isNormCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_0 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 0 false = [[1, 9], [6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hr1_0 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 0 true = [[1, 9], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_0 : isNormCNF [[1, 9], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_1 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 1 false = [[9], [0, 6, 8], [3, 12, 14], [8, 13, 14]] := rfl
  have hn0_1 : isNormCNF [[9], [0, 6, 8], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr1_1 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 1 true = [[0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_1 : isNormCNF [[0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_3 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 3 false = [[1, 9], [12, 14], [0, 6, 8], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn0_3 : isNormCNF [[1, 9], [12, 14], [0, 6, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_3 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 3 true = [[1, 9], [0, 6, 8], [8, 13, 14], [6, 9, 12, 13]] := rfl
  have hn1_3 : isNormCNF [[1, 9], [0, 6, 8], [8, 13, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_6 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 6 false = [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[0, 8], [1, 9], [3, 12, 14], [8, 13, 14], [9, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 6 true = [[1, 9], [3, 12, 14], [8, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[1, 9], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 8 false = [[0, 6], [1, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[0, 6], [1, 9], [13, 14], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 8 true = [[1, 9], [3, 12, 14], [6, 9, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[1, 9], [3, 12, 14], [6, 9, 12, 13]] = true := rfl
  have hr0_9 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 9 false = [[1], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_9 : isNormCNF [[1], [0, 6, 8], [3, 12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_9 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 9 true = [[0, 6, 8], [3, 12, 14], [8, 13, 14]] := rfl
  have hn1_9 : isNormCNF [[0, 6, 8], [3, 12, 14], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 12 false = [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[1, 9], [3, 14], [0, 6, 8], [6, 9, 13], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 12 true = [[1, 9], [0, 6, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[1, 9], [0, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 13 false = [[1, 9], [8, 14], [0, 6, 8], [3, 12, 14], [6, 9, 12]] := rfl
  have hn0_13 : isNormCNF [[1, 9], [8, 14], [0, 6, 8], [3, 12, 14], [6, 9, 12]] = true := rfl
  have hr1_13 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 13 true = [[1, 9], [0, 6, 8], [3, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[1, 9], [0, 6, 8], [3, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 14 false = [[1, 9], [3, 12], [8, 13], [0, 6, 8], [6, 9, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[1, 9], [3, 12], [8, 13], [0, 6, 8], [6, 9, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 9], [0, 6, 8], [3, 12, 14], [8, 13, 14], [6, 9, 12, 13]] 14 true = [[1, 9], [0, 6, 8], [6, 9, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[1, 9], [0, 6, 8], [6, 9, 12, 13]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 9, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_K5_p_3678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km4 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d1 hn hr0_0 rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km4 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn1_12 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_12 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km1_d2 hn hn1_12 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3678)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3676) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3678) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3678)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_K5_p_3703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km3 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km3 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km4 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_K5_p_3703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km3 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3703)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3703) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3703)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_3702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_3702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn0_12 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km4 hn hn1_3 hr1_3 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn1_13 hr0_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn0_13 hr1_3 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km1_d2 hn hn1_13 hr1_3 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3702)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d1 hn hr0_3 rfl (le_of_ble rfl) s_K5_p_3699) (fg_km1_d2 hn hn0_14 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3702) (fg_km4 hn hn1_3 hr1_3 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_1528)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1528) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_1528)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3175) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3175)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km3 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_3498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km3 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3498)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3498) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3498)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_3724)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3724) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3724)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_3728) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_3744)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_3746 : FcLB (evalCNF [[6, 8], [12, 14], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_3667

theorem s_K5_p_3747 : FcLB (evalCNF [[12, 14], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1474

theorem s_K5_p_3748 : FcLB (evalCNF [[12, 14], [0, 6, 8], [1, 9, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 12 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_K5_p_3746 s_K5_p_3747

theorem s_K5_p_3749 : FcLB (evalCNF [[8], [9, 11], [9, 13]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_1028

end FcKernel.Certs
