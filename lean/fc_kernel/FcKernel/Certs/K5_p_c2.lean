import FcKernel.CertHelpers
import FcKernel.Certs.K5_p_c0
import FcKernel.Certs.K5_p_c1

namespace FcKernel.Certs

theorem s_K5_p_500 : FcLB (evalCNF [[5, 8], [5, 10, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_303

theorem s_K5_p_501 : FcLB (evalCNF [[12], [5, 8], [5, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_500

theorem s_K5_p_502 : FcLB (evalCNF [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_496

theorem s_K5_p_503 : FcLB (evalCNF [[5, 10], [12, 13], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_504 : FcLB (evalCNF [[12, 13], [5, 10, 11], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_503

theorem s_K5_p_505 : FcLB (evalCNF [[5, 8], [10, 14], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_506 : FcLB (evalCNF [[13], [5, 8], [10, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_505

theorem s_K5_p_507 : FcLB (evalCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 5 false = [[8], [10, 11], [12, 13], [10, 12, 14]] := rfl
  have hn0_5 : isNormCNF [[8], [10, 11], [12, 13], [10, 12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 5 true = [[12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr0_8 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 8 false = [[5], [12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5], [12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 8 true = [[12, 13], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[12, 13], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 10 false = [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 10 true = [[5, 8], [12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 8], [12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 11 false = [[5, 8], [5, 10], [12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 8], [5, 10], [12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 11 true = [[5, 8], [12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 8], [12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 12 false = [[13], [5, 8], [10, 14], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[13], [5, 8], [10, 14], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 12 true = [[5, 8], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 13 false = [[12], [5, 8], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[12], [5, 8], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 13 true = [[5, 8], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 8], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 14 false = [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] 14 true = [[5, 8], [12, 13], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 8], [12, 13], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km5 hn hn1_8 hr0_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_444 rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km4 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_482)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_444 rfl (le_of_ble rfl) s_K5_p_482) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_499) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km5 hn hn1_13 hr0_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_444 rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_482) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_482)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km4 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km5 hn hn0_12 hr1_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_504 rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km5 hn hn1_13 hr1_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_504 rfl (le_of_ble rfl) s_K5_p_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km4 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km3 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_499)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_497)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km5 hn hn1_13 hr0_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_506 rfl (le_of_ble rfl) s_K5_p_499) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_499) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_499)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km4 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_499) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_499)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km4 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_502)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_508 : FcLB (evalCNF [[6, 12, 13], [10, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_478

theorem s_K5_p_509 : FcLB (evalCNF [[5, 10, 11], [10, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_441

theorem s_K5_p_510 : FcLB (evalCNF [[11], [12, 14]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_280

theorem s_K5_p_511 : FcLB (evalCNF [[6], [11], [12, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_510

theorem s_K5_p_512 : FcLB (evalCNF [[6, 12], [11, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_513 : FcLB (evalCNF [[5, 11], [11, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_514 : FcLB (evalCNF [[5, 6], [6, 12], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_515 : FcLB (evalCNF [[5, 6], [5, 11], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_516 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_517 : FcLB (evalCNF [[12], [11, 14]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_69

theorem s_K5_p_518 : FcLB (evalCNF [[5], [12], [11, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_517

theorem s_K5_p_519 : FcLB (evalCNF [[14], [6, 12]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_467

theorem s_K5_p_520 : FcLB (evalCNF [[5], [14], [6, 12]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_519

theorem s_K5_p_521 : FcLB (evalCNF [[14], [5, 11]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_299

theorem s_K5_p_522 : FcLB (evalCNF [[6], [14], [5, 11]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_521

theorem s_K5_p_523 : FcLB (evalCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]]) 7 :=
  have hn : isNormCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 5 false = [[6], [11], [12, 14]] := rfl
  have hn0_5 : isNormCNF [[6], [11], [12, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 5 true = [[6, 12], [11, 14], [12, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 6 false = [[5], [12], [11, 14]] := rfl
  have hn0_6 : isNormCNF [[5], [12], [11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 6 true = [[5, 11], [11, 14], [12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 11], [11, 14], [12, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 11 false = [[5], [14], [6, 12]] := rfl
  have hn0_11 : isNormCNF [[5], [14], [6, 12]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 11 true = [[5, 6], [6, 12], [12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [6, 12], [12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 12 false = [[6], [14], [5, 11]] := rfl
  have hn0_12 : isNormCNF [[6], [14], [5, 11]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 12 true = [[5, 6], [5, 11], [11, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [5, 11], [11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 14 false = [[11], [12], [5, 6]] := rfl
  have hn0_14 : isNormCNF [[11], [12], [5, 6]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [5, 11], [6, 12], [11, 14], [12, 14]] 14 true = [[5, 6], [5, 11], [6, 12]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [5, 11], [6, 12]] = true := rfl
  cnf_first_gate (vs := [5, 6, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_511 rfl (le_of_ble rfl) s_K5_p_512) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_513) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_512) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_512)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_511 rfl (le_of_ble rfl) s_K5_p_512) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_514) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_512) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_512)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_511 rfl (le_of_ble rfl) s_K5_p_512) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_515) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_512) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_512)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_511 rfl (le_of_ble rfl) s_K5_p_512) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_516) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_512) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_512)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_518 rfl (le_of_ble rfl) s_K5_p_513) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_514) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_513) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_513)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_518 rfl (le_of_ble rfl) s_K5_p_513) (fg_km2_d2 hn hn0_6 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_515) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_513) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_513)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_518 rfl (le_of_ble rfl) s_K5_p_513) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_516) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_513) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_513)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_520 rfl (le_of_ble rfl) s_K5_p_514) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_515) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_514) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_514)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_520 rfl (le_of_ble rfl) s_K5_p_514) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_516) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_514) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_514)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_522 rfl (le_of_ble rfl) s_K5_p_515) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_516) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_515) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_515)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_524 : FcLB (evalCNF [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_525 : FcLB (evalCNF [[10], [13, 14]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_276

theorem s_K5_p_526 : FcLB (evalCNF [[6], [10], [13, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_525

theorem s_K5_p_527 : FcLB (evalCNF [[6, 13], [10, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_528 : FcLB (evalCNF [[5, 10], [10, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_529 : FcLB (evalCNF [[5, 6], [6, 13], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_530 : FcLB (evalCNF [[5, 6], [5, 10], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_531 : FcLB (evalCNF [[5, 6], [5, 10], [6, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_532 : FcLB (evalCNF [[13], [10, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_73

theorem s_K5_p_533 : FcLB (evalCNF [[5], [13], [10, 14]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_532

theorem s_K5_p_534 : FcLB (evalCNF [[14], [6, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_89

theorem s_K5_p_535 : FcLB (evalCNF [[5], [14], [6, 13]]) 3 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_534

theorem s_K5_p_536 : FcLB (evalCNF [[5]]) 0 :=
  cnf_triv [[5]]

theorem s_K5_p_537 : FcLB (evalCNF [[5, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_536

theorem s_K5_p_538 : FcLB (evalCNF [[14], [5, 10]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_537

theorem s_K5_p_539 : FcLB (evalCNF [[6], [14], [5, 10]]) 3 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_538

theorem s_K5_p_540 : FcLB (evalCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]]) 7 :=
  have hn : isNormCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 5 false = [[6], [10], [13, 14]] := rfl
  have hn0_5 : isNormCNF [[6], [10], [13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 5 true = [[6, 13], [10, 14], [13, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 6 false = [[5], [13], [10, 14]] := rfl
  have hn0_6 : isNormCNF [[5], [13], [10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 6 true = [[5, 10], [10, 14], [13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10], [10, 14], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 10 false = [[5], [14], [6, 13]] := rfl
  have hn0_10 : isNormCNF [[5], [14], [6, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 10 true = [[5, 6], [6, 13], [13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [6, 13], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 13 false = [[6], [14], [5, 10]] := rfl
  have hn0_13 : isNormCNF [[6], [14], [5, 10]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 13 true = [[5, 6], [5, 10], [10, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6], [5, 10], [10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 14 false = [[10], [13], [5, 6]] := rfl
  have hn0_14 : isNormCNF [[10], [13], [5, 6]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [5, 10], [6, 13], [10, 14], [13, 14]] 14 true = [[5, 6], [5, 10], [6, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [5, 10], [6, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 10, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_526 rfl (le_of_ble rfl) s_K5_p_527) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_528) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_527) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_526 rfl (le_of_ble rfl) s_K5_p_527) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_529) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_527) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_526 rfl (le_of_ble rfl) s_K5_p_527) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_530) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_527) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_527)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_526 rfl (le_of_ble rfl) s_K5_p_527) (fg_km2_d2 hn hn0_5 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_531) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_527) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_527)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_533 rfl (le_of_ble rfl) s_K5_p_528) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_529) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_528) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_528)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_533 rfl (le_of_ble rfl) s_K5_p_528) (fg_km2_d2 hn hn0_6 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_530) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_528) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_528)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_533 rfl (le_of_ble rfl) s_K5_p_528) (fg_km2_d2 hn hn0_6 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_531) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_528) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_528)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_535 rfl (le_of_ble rfl) s_K5_p_529) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_530) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_529) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_529)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_535 rfl (le_of_ble rfl) s_K5_p_529) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_531) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_529) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_529)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_539 rfl (le_of_ble rfl) s_K5_p_530) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_531) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_530) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_530)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩

theorem s_K5_p_541 : FcLB (evalCNF [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_540

theorem s_K5_p_542 : FcLB (evalCNF [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_540

theorem s_K5_p_543 : FcLB (evalCNF [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_544 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_545 : FcLB (evalCNF [[6], [10, 11], [10, 12], [11, 13]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_544

theorem s_K5_p_546 : FcLB (evalCNF [[10, 12], [11, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_547 : FcLB (evalCNF [[10, 12], [11, 13], [12, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_548 : FcLB (evalCNF [[5], [10, 12], [11, 13], [12, 13]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_547

theorem s_K5_p_549 : FcLB (evalCNF [[10, 12], [11, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_550 : FcLB (evalCNF [[5, 6], [5, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_551 : FcLB (evalCNF [[12], [5, 6], [5, 11], [11, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_550

theorem s_K5_p_552 : FcLB (evalCNF [[5, 6], [11, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_553 : FcLB (evalCNF [[5, 6], [5, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_554 : FcLB (evalCNF [[13], [5, 6], [5, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_553

theorem s_K5_p_555 : FcLB (evalCNF [[5, 6], [10, 12], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_556 : FcLB (evalCNF [[5, 6], [6, 13], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_557 : FcLB (evalCNF [[10], [5, 6], [6, 13], [11, 13]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_556

theorem s_K5_p_558 : FcLB (evalCNF [[5, 6], [11, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_559 : FcLB (evalCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]]) 8 :=
  have hn : isNormCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 5 false = [[6], [10, 11], [10, 12], [11, 13]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 5 true = [[10, 12], [11, 13], [6, 12, 13]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 6 false = [[5], [10, 12], [11, 13], [12, 13]] := rfl
  have hn0_6 : isNormCNF [[5], [10, 12], [11, 13], [12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 6 true = [[10, 12], [11, 13], [5, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[10, 12], [11, 13], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 10 false = [[12], [5, 6], [5, 11], [11, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [5, 6], [5, 11], [11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 10 true = [[5, 6], [11, 13], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [11, 13], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 11 false = [[13], [5, 6], [5, 10], [10, 12]] := rfl
  have hn0_11 : isNormCNF [[13], [5, 6], [5, 10], [10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 11 true = [[5, 6], [10, 12], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [10, 12], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 12 false = [[10], [5, 6], [6, 13], [11, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [5, 6], [6, 13], [11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 12 true = [[5, 6], [11, 13], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [11, 13], [5, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 13 false = [[11], [5, 6], [6, 12], [10, 12]] := rfl
  have hn0_13 : isNormCNF [[11], [5, 6], [6, 12], [10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] 13 true = [[5, 6], [10, 12], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[5, 6], [10, 12], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_546) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_546) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_546) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_546) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_546)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_545) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_546) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_546)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_549) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_549) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_549) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_549)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_548) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_549) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_549)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_551) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_551) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_552) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_551) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_551) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_552) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_551) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_551) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_552) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_552)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_554) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_554) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_555) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_555)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_554) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_554) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_555) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_555)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_557) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_557) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_558) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_558)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_560 : FcLB (evalCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 5 false = [[6], [10, 11], [10, 12, 14], [11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 5 true = [[6, 12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 6 false = [[5], [12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[5], [12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 6 true = [[5, 10, 11], [10, 12, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10, 11], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 10 false = [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 10 true = [[5, 6], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 11 false = [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 11 true = [[5, 6], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 12 false = [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 12 true = [[5, 6], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 13 false = [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 13 true = [[5, 6], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 14 false = [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] 14 true = [[5, 6], [5, 10, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6], [5, 10, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_508) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_508) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_508) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_508) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_508) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_508)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_508) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_508)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_509) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_509)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_509) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_509)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_509) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_509)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_509) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_509)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_509) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_509)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_541)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_542)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_561 : FcLB (evalCNF [[12, 14], [6, 12, 13], [8, 13, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_289

theorem s_K5_p_562 : FcLB (evalCNF [[12, 14], [6, 12, 13], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_561

theorem s_K5_p_563 : FcLB (evalCNF [[5], [12, 14], [6, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_561

theorem s_K5_p_564 : FcLB (evalCNF [[5, 11], [5, 6, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_301

theorem s_K5_p_565 : FcLB (evalCNF [[5, 11], [5, 6, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_564

theorem s_K5_p_566 : FcLB (evalCNF [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_567 : FcLB (evalCNF [[12], [5, 11], [5, 6, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_564

theorem s_K5_p_568 : FcLB (evalCNF [[5, 6], [12, 14], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_569 : FcLB (evalCNF [[12, 14], [5, 6, 8], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_568

theorem s_K5_p_570 : FcLB (evalCNF [[5, 11], [6, 13], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_571 : FcLB (evalCNF [[14], [5, 11], [6, 13], [5, 6, 8]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_570

theorem s_K5_p_572 : FcLB (evalCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 5 false = [[11], [6, 8], [12, 14], [6, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[11], [6, 8], [12, 14], [6, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 5 true = [[12, 14], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 6 false = [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [5, 11], [12, 13], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 6 true = [[5, 11], [12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 11], [12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 8 false = [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 8 true = [[5, 11], [12, 14], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[5, 11], [12, 14], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 11 false = [[5], [12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 11 true = [[12, 14], [5, 6, 8], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[12, 14], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 12 false = [[14], [5, 11], [6, 13], [5, 6, 8]] := rfl
  have hn0_12 : isNormCNF [[14], [5, 11], [6, 13], [5, 6, 8]] = true := rfl
  have hr1_12 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 12 true = [[5, 11], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 11], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 13 false = [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 13 true = [[5, 11], [12, 14], [5, 6, 8]] := rfl
  have hn1_13 : isNormCNF [[5, 11], [12, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 14 false = [[12], [5, 11], [5, 6, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[12], [5, 11], [5, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] 14 true = [[5, 11], [5, 6, 8], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 11], [5, 6, 8], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km4 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km5 hn hn1_11 hr0_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_476 rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_562)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_476 rfl (le_of_ble rfl) s_K5_p_562) (fg_km2_d2 hn hn0_5 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_565) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km4 hn hn0_5 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_562)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km5 hn hn1_14 hr0_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_476 rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_562) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_562)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km3 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_306)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_306)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km5 hn hn0_12 hr1_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_569 rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_565)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km4 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km5 hn hn1_14 hr1_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_569 rfl (le_of_ble rfl) s_K5_p_563)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km4 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_565) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_565)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km5 hn hn1_14 hr0_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_571 rfl (le_of_ble rfl) s_K5_p_565) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_565) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_565)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_566)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_573 : FcLB (evalCNF [[6, 12, 13], [8, 13, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_481

theorem s_K5_p_574 : FcLB (evalCNF [[5, 6, 8], [6, 12, 13], [8, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_451

theorem s_K5_p_575 : FcLB (evalCNF [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_540

theorem s_K5_p_576 : FcLB (evalCNF [[6, 8], [6, 12], [8, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_577 : FcLB (evalCNF [[10], [6, 8], [6, 12], [8, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_576

theorem s_K5_p_578 : FcLB (evalCNF [[6, 12], [8, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_579 : FcLB (evalCNF [[5, 8], [5, 10], [8, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_580 : FcLB (evalCNF [[12], [5, 8], [5, 10], [8, 14]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_579

theorem s_K5_p_581 : FcLB (evalCNF [[5, 10], [8, 14], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_582 : FcLB (evalCNF [[5, 6], [5, 10], [6, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_583 : FcLB (evalCNF [[14], [5, 6], [5, 10], [6, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_582

theorem s_K5_p_584 : FcLB (evalCNF [[5, 10], [6, 12], [10, 12, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_585 : FcLB (evalCNF [[6, 12], [8, 14], [12, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_586 : FcLB (evalCNF [[5], [6, 12], [8, 14], [12, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_585

theorem s_K5_p_587 : FcLB (evalCNF [[6, 12], [8, 14], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_588 : FcLB (evalCNF [[5, 10], [8, 14], [10, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_589 : FcLB (evalCNF [[6], [5, 10], [8, 14], [10, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_588

theorem s_K5_p_590 : FcLB (evalCNF [[5, 10], [8, 14], [5, 6, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_591 : FcLB (evalCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]]) 8 :=
  have hn : isNormCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 5 false = [[10], [6, 8], [6, 12], [8, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 5 true = [[6, 12], [8, 14], [10, 12, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 6 false = [[12], [5, 8], [5, 10], [8, 14]] := rfl
  have hn0_6 : isNormCNF [[12], [5, 8], [5, 10], [8, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 6 true = [[5, 10], [8, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10], [8, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 8 false = [[14], [5, 6], [5, 10], [6, 12]] := rfl
  have hn0_8 : isNormCNF [[14], [5, 6], [5, 10], [6, 12]] = true := rfl
  have hr1_8 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 8 true = [[5, 10], [6, 12], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10], [6, 12], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 10 false = [[5], [6, 12], [8, 14], [12, 14]] := rfl
  have hn0_10 : isNormCNF [[5], [6, 12], [8, 14], [12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 10 true = [[6, 12], [8, 14], [5, 6, 8]] := rfl
  have hn1_10 : isNormCNF [[6, 12], [8, 14], [5, 6, 8]] = true := rfl
  have hr0_12 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 12 false = [[6], [5, 10], [8, 14], [10, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [5, 10], [8, 14], [10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 12 true = [[5, 10], [8, 14], [5, 6, 8]] := rfl
  have hn1_12 : isNormCNF [[5, 10], [8, 14], [5, 6, 8]] = true := rfl
  have hr0_14 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 14 false = [[8], [5, 10], [6, 12], [10, 12]] := rfl
  have hn0_14 : isNormCNF [[8], [5, 10], [6, 12], [10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] 14 true = [[5, 10], [6, 12], [5, 6, 8]] := rfl
  have hn1_14 : isNormCNF [[5, 10], [6, 12], [5, 6, 8]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 10, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_578) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_578) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_578) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_578) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_577) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_578) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_578)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_581) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_581) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_581) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_580) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_581) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_581)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_583) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_583) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_584) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_583) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_583) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_584) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_584)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_583) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_583) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_584) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_584)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_586) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_586) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_587) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_587)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_586) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_586) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_587) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_587)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_589) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_589) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_590) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_590)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_592 : FcLB (evalCNF [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_496

theorem s_K5_p_593 : FcLB (evalCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 5 false = [[10], [6, 8], [6, 12, 13], [8, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 5 true = [[6, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 6 false = [[5, 8], [5, 10], [12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [5, 10], [12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 6 true = [[5, 10], [8, 13, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 8 false = [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 8 true = [[5, 10], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 10 false = [[5], [12, 14], [6, 12, 13], [8, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5], [12, 14], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 10 true = [[5, 6, 8], [6, 12, 13], [8, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 8], [6, 12, 13], [8, 13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 12 false = [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 12 true = [[5, 10], [5, 6, 8], [8, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 10], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 13 false = [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 13 true = [[5, 10], [5, 6, 8], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 10], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 14 false = [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] 14 true = [[5, 10], [5, 6, 8], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 10], [5, 6, 8], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_573) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_573) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_573) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_573) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_573) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_452) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_573) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_573)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_497)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_497) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_497)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_541)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_574) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_574) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_574)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_563) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_574) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_574)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_575)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_591)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_594 : FcLB (evalCNF [[10, 14], [5, 10, 11], [8, 11, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_82

theorem s_K5_p_595 : FcLB (evalCNF [[10, 14], [5, 10, 11], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_594

theorem s_K5_p_596 : FcLB (evalCNF [[6, 13], [5, 6, 8], [8, 11, 13]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_91

theorem s_K5_p_597 : FcLB (evalCNF [[6, 13], [5, 6, 8], [8, 11, 13, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_596

theorem s_K5_p_598 : FcLB (evalCNF [[6], [10, 14], [5, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_594

theorem s_K5_p_599 : FcLB (evalCNF [[10], [6, 13], [5, 6, 8], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_596

theorem s_K5_p_600 : FcLB (evalCNF [[5, 6], [10, 14], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_601 : FcLB (evalCNF [[10, 14], [5, 6, 8], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_600

theorem s_K5_p_602 : FcLB (evalCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]]) 10 :=
  have hn : isNormCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 5 false = [[6, 8], [6, 13], [10, 11], [10, 14], [8, 11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 5 true = [[6, 13], [10, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 13], [10, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 6 false = [[13], [5, 8], [10, 14], [5, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[13], [5, 8], [10, 14], [5, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 6 true = [[10, 14], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[10, 14], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 8 false = [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 8 true = [[6, 13], [10, 14], [5, 10, 11]] := rfl
  have hn1_8 : isNormCNF [[6, 13], [10, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 10 false = [[14], [5, 11], [6, 13], [5, 6, 8]] := rfl
  have hn0_10 : isNormCNF [[14], [5, 11], [6, 13], [5, 6, 8]] = true := rfl
  have hr1_10 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 10 true = [[6, 13], [5, 6, 8], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 13], [5, 6, 8], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 11 false = [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [6, 13], [10, 14], [5, 6, 8], [8, 13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 11 true = [[6, 13], [10, 14], [5, 6, 8]] := rfl
  have hn1_11 : isNormCNF [[6, 13], [10, 14], [5, 6, 8]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 13 false = [[6], [10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 13 true = [[10, 14], [5, 6, 8], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[10, 14], [5, 6, 8], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 14 false = [[10], [6, 13], [5, 6, 8], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10], [6, 13], [5, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] 14 true = [[6, 13], [5, 6, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 13], [5, 6, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_595)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km3 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_97)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_97)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_595)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_506 rfl (le_of_ble rfl) s_K5_p_595) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_597) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km5 hn hn1_13 hr0_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_506 rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_595)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km5 hn hn1_14 hr0_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_506 rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_595) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_595)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_597)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_597) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km5 hn hn1_13 hr0_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_571 rfl (le_of_ble rfl) s_K5_p_597) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_597) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_597)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km5 hn hn1_14 hr0_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_571 rfl (le_of_ble rfl) s_K5_p_597) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_597) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_597)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_575)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_575) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_575)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km5 hn hn1_14 hr1_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_601 rfl (le_of_ble rfl) s_K5_p_598)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_603 : FcLB (evalCNF [[5, 10, 11], [8, 11, 14], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_446

theorem s_K5_p_604 : FcLB (evalCNF [[5, 6, 8], [5, 10, 11], [8, 11, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_500

theorem s_K5_p_605 : FcLB (evalCNF [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_470

theorem s_K5_p_606 : FcLB (evalCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]]) 10 :=
  have hn : isNormCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 5 false = [[6, 8], [6, 12], [10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 5 true = [[6, 12], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 12], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 6 false = [[12], [5, 8], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_6 : isNormCNF [[12], [5, 8], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 6 true = [[5, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr0_8 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 8 false = [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_8 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 8 true = [[6, 12], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[6, 12], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 10 false = [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [6, 12], [12, 14], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 10 true = [[6, 12], [5, 6, 8], [8, 11, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 12], [5, 6, 8], [8, 11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 11 false = [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [6, 12], [8, 14], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 11 true = [[6, 12], [5, 6, 8], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 12], [5, 6, 8], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 12 false = [[6], [10, 14], [5, 10, 11], [8, 11, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [10, 14], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 12 true = [[5, 6, 8], [5, 10, 11], [8, 11, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 8], [5, 10, 11], [8, 11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 14 false = [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] 14 true = [[6, 12], [5, 6, 8], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 12], [5, 6, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_471)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_471) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_471)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_603) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_603) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_603) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_603) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_603)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_501) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_603) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_603)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_566) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_566)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_604)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_591) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_591)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_598) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_604) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_604)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_607 : FcLB (evalCNF [[5, 6, 8], [6, 12, 13], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_449

theorem s_K5_p_608 : FcLB (evalCNF [[5, 6, 8], [5, 10, 11], [8, 11, 13]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_498

theorem s_K5_p_609 : FcLB (evalCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]]) 10 :=
  have hn : isNormCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_5 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 5 false = [[6, 8], [10, 11], [10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hr1_5 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 5 true = [[10, 12], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_5 : isNormCNF [[10, 12], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_6 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 6 false = [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [10, 12], [12, 13], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr1_6 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 6 true = [[10, 12], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_6 : isNormCNF [[10, 12], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_8 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 8 false = [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] = true := rfl
  have hr1_8 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 8 true = [[10, 12], [5, 10, 11], [6, 12, 13]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [5, 10, 11], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 10 false = [[12], [5, 11], [5, 6, 8], [8, 11, 13]] := rfl
  have hn0_10 : isNormCNF [[12], [5, 11], [5, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_10 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 10 true = [[5, 6, 8], [6, 12, 13], [8, 11, 13]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 8], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr0_11 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 11 false = [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [8, 13], [10, 12], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 11 true = [[10, 12], [5, 6, 8], [6, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [5, 6, 8], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 12 false = [[10], [6, 13], [5, 6, 8], [8, 11, 13]] := rfl
  have hn0_12 : isNormCNF [[10], [6, 13], [5, 6, 8], [8, 11, 13]] = true := rfl
  have hr1_12 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 12 true = [[5, 6, 8], [5, 10, 11], [8, 11, 13]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 8], [5, 10, 11], [8, 11, 13]] = true := rfl
  have hr0_13 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 13 false = [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [8, 11], [10, 12], [5, 6, 8], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] 13 true = [[10, 12], [5, 6, 8], [5, 10, 11]] := rfl
  have hn1_13 : isNormCNF [[10, 12], [5, 6, 8], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km2_d2 hn hn1_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_472) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_472)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_502)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km2_d2 hn hn1_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_502) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_502)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_559)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_607) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_607) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_607)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_567) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_607) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_607)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_608)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_592) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_605) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_592)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_599) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_608) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_608)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_610 : FcLB (evalCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]]) 12 :=
  have hn : isNormCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 5 false = [[6, 8], [10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 5 true = [[6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 6 false = [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 8], [12, 13], [5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 6 true = [[5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10, 11], [10, 12, 14], [8, 11, 13, 14]] = true := rfl
  have hr0_8 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 8 false = [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_8 : isNormCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_8 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 8 true = [[5, 10, 11], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_8 : isNormCNF [[5, 10, 11], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 10 false = [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [12, 14], [5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 10 true = [[5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 8], [6, 12, 13], [8, 11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 11 false = [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [5, 6, 8], [6, 12, 13], [8, 13, 14], [10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 11 true = [[5, 6, 8], [6, 12, 13], [10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6, 8], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 12 false = [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [10, 14], [5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 12 true = [[5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 8], [5, 10, 11], [8, 11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 13 false = [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [5, 6, 8], [5, 10, 11], [8, 11, 14], [10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 13 true = [[5, 6, 8], [5, 10, 11], [10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6, 8], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 14 false = [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] := rfl
  have hn0_14 : isNormCNF [[10, 12], [5, 6, 8], [5, 10, 11], [6, 12, 13], [8, 11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13], [10, 12, 14], [8, 11, 13, 14]] 14 true = [[5, 6, 8], [5, 10, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 8], [5, 10, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 8, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_477) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_477)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_K5_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_507)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_507) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_507)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_8 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km3 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_8 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_13 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_560)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_572) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_572)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_593) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_593)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_602)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_602) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_602)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_606) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_609) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_606)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_611 : FcLB (evalCNF [[5, 6, 8], [10, 12, 14], [5, 9, 10, 11], [6, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_610

theorem s_K5_p_612 : FcLB (evalCNF [[10, 11], [12, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_613 : FcLB (evalCNF [[7], [10, 11], [12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_612

theorem s_K5_p_614 : FcLB (evalCNF [[10, 11], [7, 10, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_75

theorem s_K5_p_615 : FcLB (evalCNF [[10, 11], [11, 13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_614

theorem s_K5_p_616 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K5_p_617 : FcLB (evalCNF [[7], [12]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_616

theorem s_K5_p_618 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K5_p_619 : FcLB (evalCNF [[6], [12]]) 1 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_618

theorem s_K5_p_620 : FcLB (evalCNF [[6, 7], [6, 12], [7, 12]]) 4 :=
  have hn : isNormCNF [[6, 7], [6, 12], [7, 12]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 12], [7, 12]] 6 false = [[7], [12]] := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 12], [7, 12]] 6 true = [[7, 12]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 12], [7, 12]] 7 false = [[6], [12]] := rfl
  have hn0_7 : isNormCNF [[6], [12]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 12], [7, 12]] 7 true = [[6, 12]] := rfl
  have hn1_7 : isNormCNF [[6, 12]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [6, 12], [7, 12]] 12 false = [[6], [7]] := rfl
  have hn0_12 : isNormCNF [[6], [7]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [6, 12], [7, 12]] 12 true = [[6, 7]] := rfl
  have hn1_12 : isNormCNF [[6, 7]] = true := rfl
  cnf_first_gate (vs := [6, 7, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_617) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_617) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_262) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_262)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_617) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_617) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_262) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_262)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_619) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_619) (fg_km1_d2 hn hn0_12 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_467) (fg_km1_d2 hn hn1_12 hr1_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_467)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_621 : FcLB (evalCNF [[6, 7], [6, 12], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_620

theorem s_K5_p_622 : FcLB (evalCNF [[6, 7], [6, 12, 13], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_621

theorem s_K5_p_623 : FcLB (evalCNF [[11], [6, 7], [6, 12, 13], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_622

theorem s_K5_p_624 : FcLB (evalCNF [[6, 7], [7, 12], [6, 12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_620

theorem s_K5_p_625 : FcLB (evalCNF [[6, 7], [6, 12, 13], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_624

theorem s_K5_p_626 : FcLB (evalCNF [[6, 7], [6, 12, 13], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_625

theorem s_K5_p_627 : FcLB (evalCNF [[6], [10, 11], [11, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_445

theorem s_K5_p_628 : FcLB (evalCNF [[10, 11], [11, 14], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_74

theorem s_K5_p_629 : FcLB (evalCNF [[10, 11], [11, 14], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_630 : FcLB (evalCNF [[11], [6, 7], [6, 12], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_621

theorem s_K5_p_631 : FcLB (evalCNF [[6, 7], [6, 12], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_620

theorem s_K5_p_632 : FcLB (evalCNF [[6, 7], [6, 12], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_631

theorem s_K5_p_633 : FcLB (evalCNF [[6], [10, 11], [11, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_634 : FcLB (evalCNF [[11], [6, 7], [6, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_631

theorem s_K5_p_635 : FcLB (evalCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]]) 8 :=
  have hn : isNormCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 6 false = [[7], [12], [10, 11], [11, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [12], [10, 11], [11, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 6 true = [[10, 11], [11, 14], [7, 10, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 7 false = [[6], [10, 11], [11, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [10, 11], [11, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 7 true = [[6, 12], [10, 11], [11, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 12], [10, 11], [11, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 10 false = [[11], [6, 7], [6, 12], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [6, 7], [6, 12], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 10 true = [[6, 7], [6, 12], [11, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 12], [11, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 11 false = [[10], [14], [6, 7], [6, 12]] := rfl
  have hn0_11 : isNormCNF [[10], [14], [6, 7], [6, 12]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 11 true = [[6, 7], [6, 12], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 12], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 12 false = [[6], [10, 11], [11, 14], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [10, 11], [11, 14], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 12 true = [[6, 7], [10, 11], [11, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [10, 11], [11, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 14 false = [[11], [6, 7], [6, 12], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[11], [6, 7], [6, 12], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] 14 true = [[6, 7], [6, 12], [10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [6, 12], [10, 11]] = true := rfl
  cnf_first_gate (vs := [6, 7, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km3 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km3 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_629)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_632) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_633) (fg_km3 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_634) (fg_km3 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_629) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_629)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km3 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_633) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_627)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_627) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_634) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_627)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km3 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_632)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_633) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_630)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_630) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_634) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_630)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_633) (fg_km3 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_632) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_632) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_632)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_634) (fg_km3 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_632) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_632) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_632)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_633) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_633) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_634) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_633)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_636 : FcLB (evalCNF [[6, 7], [10, 11], [11, 13], [6, 12, 13], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_637 : FcLB (evalCNF [[6, 13], [10, 11], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_638 : FcLB (evalCNF [[10, 11], [6, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_637

theorem s_K5_p_639 : FcLB (evalCNF [[6, 7], [11, 13], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_640 : FcLB (evalCNF [[6, 7], [6, 12, 13], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_639

theorem s_K5_p_641 : FcLB (evalCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 10 :=
  have hn : isNormCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 6 false = [[7], [10, 11], [12, 13], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[7], [10, 11], [12, 13], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 6 true = [[10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 7 false = [[6], [10, 11], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[6], [10, 11], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 7 true = [[10, 11], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[10, 11], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 10 false = [[11], [6, 7], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[11], [6, 7], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 10 true = [[6, 7], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 7], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 11 false = [[10], [6, 7], [13, 14], [6, 12, 13]] := rfl
  have hn0_11 : isNormCNF [[10], [6, 7], [13, 14], [6, 12, 13]] = true := rfl
  have hr1_11 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 11 true = [[6, 7], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 7], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 12 false = [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 12 true = [[6, 7], [10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[6, 7], [10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 13 false = [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 13 true = [[6, 7], [10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[6, 7], [10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 14 false = [[6, 7], [10, 11], [11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[6, 7], [10, 11], [11, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 14 true = [[6, 7], [10, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[6, 7], [10, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [6, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km5 hn hn1_7 hr0_6 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_613 rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_615)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km5 hn hn1_10 hr0_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_613 rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_615)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_613 rfl (le_of_ble rfl) s_K5_p_615) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_626) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_615)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km4 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_615)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km4 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_615)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km4 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_615) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_615)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km5 hn hn1_10 hr1_7 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_638 rfl (le_of_ble rfl) s_K5_p_442)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km5 hn hn0_11 hr1_7 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_638 rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km4 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km4 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_442) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km5 hn hn0_11 hr1_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_640 rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km4 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km4 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_626) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_626) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km4 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_626) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_626)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_635)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_642 : FcLB (evalCNF [[12, 13], [7, 12, 14], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_282

theorem s_K5_p_643 : FcLB (evalCNF [[12, 13], [11, 13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_642

theorem s_K5_p_644 : FcLB (evalCNF [[5], [12, 13], [13, 14], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_480

theorem s_K5_p_645 : FcLB (evalCNF [[12, 13], [13, 14], [7, 12, 14]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_281

theorem s_K5_p_646 : FcLB (evalCNF [[12, 13], [13, 14], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_645

theorem s_K5_p_647 : FcLB (evalCNF [[5], [12, 13], [13, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_645

theorem s_K5_p_648 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_K5_p_649 : FcLB (evalCNF [[7], [10]]) 1 :=
  cnf_pin1 (v := 7) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_648

theorem s_K5_p_650 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_K5_p_651 : FcLB (evalCNF [[7, 10]]) 1 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_650

theorem s_K5_p_652 : FcLB (evalCNF [[10]]) 0 :=
  cnf_triv [[10]]

theorem s_K5_p_653 : FcLB (evalCNF [[5], [10]]) 1 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_652

theorem s_K5_p_654 : FcLB (evalCNF [[5, 7], [5, 10], [7, 10]]) 4 :=
  have hn : isNormCNF [[5, 7], [5, 10], [7, 10]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [5, 10], [7, 10]] 5 false = [[7], [10]] := rfl
  have hr1_5 : restrictCNF [[5, 7], [5, 10], [7, 10]] 5 true = [[7, 10]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [5, 10], [7, 10]] 7 false = [[5], [10]] := rfl
  have hn0_7 : isNormCNF [[5], [10]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [5, 10], [7, 10]] 7 true = [[5, 10]] := rfl
  have hn1_7 : isNormCNF [[5, 10]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [5, 10], [7, 10]] 10 false = [[5], [7]] := rfl
  have hn0_10 : isNormCNF [[5], [7]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [5, 10], [7, 10]] 10 true = [[5, 7]] := rfl
  have hn1_10 : isNormCNF [[5, 7]] = true := rfl
  cnf_first_gate (vs := [5, 7, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_649) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_649) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_651) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_651)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_649) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_649) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_651) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_651)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_653) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_653) (fg_km1_d2 hn hn0_10 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_537) (fg_km1_d2 hn hn1_10 hr1_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_537)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_655 : FcLB (evalCNF [[5, 7], [5, 10], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_654

theorem s_K5_p_656 : FcLB (evalCNF [[13], [5, 7], [5, 10], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_655

theorem s_K5_p_657 : FcLB (evalCNF [[5, 7], [5, 10], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_654

theorem s_K5_p_658 : FcLB (evalCNF [[5, 7], [5, 10], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_657

theorem s_K5_p_659 : FcLB (evalCNF [[13], [5, 7], [5, 10], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_657

theorem s_K5_p_660 : FcLB (evalCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]]) 8 :=
  have hn : isNormCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 5 false = [[7], [10], [12, 13], [13, 14]] := rfl
  have hn0_5 : isNormCNF [[7], [10], [12, 13], [13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 5 true = [[12, 13], [13, 14], [7, 10, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 7 false = [[5], [12, 13], [13, 14], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[5], [12, 13], [13, 14], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 7 true = [[5, 10], [12, 13], [13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 10], [12, 13], [13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 10 false = [[5], [12, 13], [13, 14], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[5], [12, 13], [13, 14], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 10 true = [[5, 7], [12, 13], [13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [12, 13], [13, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 12 false = [[13], [5, 7], [5, 10], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [5, 7], [5, 10], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 12 true = [[5, 7], [5, 10], [13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [5, 10], [13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 13 false = [[12], [14], [5, 7], [5, 10]] := rfl
  have hn0_13 : isNormCNF [[12], [14], [5, 7], [5, 10]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 13 true = [[5, 7], [5, 10], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [5, 10], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 14 false = [[13], [5, 7], [5, 10], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [5, 7], [5, 10], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] 14 true = [[5, 7], [5, 10], [12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 7], [5, 10], [12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 7, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km3 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_646)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km3 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_646)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km3 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_646)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_658) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_646)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_659) (fg_km3 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_646) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_646)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_644)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km3 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_644) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_659) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_644)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_647) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_659) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_647)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km3 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_658)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_656) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_659) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_656)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_659) (fg_km3 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_658) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_658) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_658)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_661 : FcLB (evalCNF [[5, 7], [5, 10, 11], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_655

theorem s_K5_p_662 : FcLB (evalCNF [[13], [5, 7], [5, 10, 11], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_661

theorem s_K5_p_663 : FcLB (evalCNF [[5, 7], [5, 10, 11], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_657

theorem s_K5_p_664 : FcLB (evalCNF [[5, 7], [5, 10, 11], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_663

theorem s_K5_p_665 : FcLB (evalCNF [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_350

theorem s_K5_p_666 : FcLB (evalCNF [[5, 11], [12, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_667 : FcLB (evalCNF [[12, 13], [5, 10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_666

theorem s_K5_p_668 : FcLB (evalCNF [[5, 7], [11, 13], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_669 : FcLB (evalCNF [[5, 7], [5, 10, 11], [11, 13, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_668

theorem s_K5_p_670 : FcLB (evalCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]]) 10 :=
  have hn : isNormCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 5 false = [[7], [10, 11], [12, 13], [11, 13, 14]] := rfl
  have hn0_5 : isNormCNF [[7], [10, 11], [12, 13], [11, 13, 14]] = true := rfl
  have hr1_5 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 5 true = [[12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr0_7 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 7 false = [[5], [12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5], [12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 7 true = [[12, 13], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[12, 13], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 10 false = [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 10 true = [[5, 7], [12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 7], [12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 11 false = [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 11 true = [[5, 7], [12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 7], [12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 12 false = [[13], [5, 7], [5, 10, 11], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[13], [5, 7], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 12 true = [[5, 7], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 7], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 13 false = [[12], [5, 7], [11, 14], [5, 10, 11]] := rfl
  have hn0_13 : isNormCNF [[12], [5, 7], [11, 14], [5, 10, 11]] = true := rfl
  have hr1_13 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 13 true = [[5, 7], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 7], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 14 false = [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] 14 true = [[5, 7], [12, 13], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[5, 7], [12, 13], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km5 hn hn1_7 hr0_5 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_613 rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km4 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km4 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km5 hn hn1_12 hr0_5 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_613 rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_643)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_613 rfl (le_of_ble rfl) s_K5_p_643) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_664) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_643)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km4 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_643) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_643)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km4 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km5 hn hn1_12 hr1_7 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_667 rfl (le_of_ble rfl) s_K5_p_479)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km5 hn hn0_13 hr1_7 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_667 rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_479) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km4 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km3 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km3 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_660)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km5 hn hn0_13 hr1_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_669 rfl (le_of_ble rfl) s_K5_p_662) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km4 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km4 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_664) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_664)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_671 : FcLB (evalCNF [[6, 12, 13], [7, 12, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_642

theorem s_K5_p_672 : FcLB (evalCNF [[13, 14], [6, 12, 13], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_645

theorem s_K5_p_673 : FcLB (evalCNF [[5], [13, 14], [6, 12, 13], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_672

theorem s_K5_p_674 : FcLB (evalCNF [[5, 6, 7], [6, 12, 13], [7, 12, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_622

theorem s_K5_p_675 : FcLB (evalCNF [[6, 7], [6, 13], [7, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_676 : FcLB (evalCNF [[11], [6, 7], [6, 13], [7, 14]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_675

theorem s_K5_p_677 : FcLB (evalCNF [[6, 13], [7, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_678 : FcLB (evalCNF [[5, 7], [5, 11], [7, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_679 : FcLB (evalCNF [[13], [5, 7], [5, 11], [7, 14]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_678

theorem s_K5_p_680 : FcLB (evalCNF [[5, 11], [7, 14], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_681 : FcLB (evalCNF [[5, 6], [5, 11], [6, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_682 : FcLB (evalCNF [[14], [5, 6], [5, 11], [6, 13]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_681

theorem s_K5_p_683 : FcLB (evalCNF [[5, 11], [6, 13], [11, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_684 : FcLB (evalCNF [[6, 13], [7, 14], [13, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_685 : FcLB (evalCNF [[5], [6, 13], [7, 14], [13, 14]]) 5 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_684

theorem s_K5_p_686 : FcLB (evalCNF [[6, 13], [7, 14], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_687 : FcLB (evalCNF [[5, 11], [7, 14], [11, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_688 : FcLB (evalCNF [[6], [5, 11], [7, 14], [11, 14]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_687

theorem s_K5_p_689 : FcLB (evalCNF [[5, 11], [7, 14], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_690 : FcLB (evalCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]]) 8 :=
  have hn : isNormCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 5 false = [[11], [6, 7], [6, 13], [7, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 5 true = [[6, 13], [7, 14], [11, 13, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 6 false = [[13], [5, 7], [5, 11], [7, 14]] := rfl
  have hn0_6 : isNormCNF [[13], [5, 7], [5, 11], [7, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 6 true = [[5, 11], [7, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 11], [7, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 7 false = [[14], [5, 6], [5, 11], [6, 13]] := rfl
  have hn0_7 : isNormCNF [[14], [5, 6], [5, 11], [6, 13]] = true := rfl
  have hr1_7 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 7 true = [[5, 11], [6, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 11], [6, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 11 false = [[5], [6, 13], [7, 14], [13, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [6, 13], [7, 14], [13, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 11 true = [[6, 13], [7, 14], [5, 6, 7]] := rfl
  have hn1_11 : isNormCNF [[6, 13], [7, 14], [5, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 13 false = [[6], [5, 11], [7, 14], [11, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [5, 11], [7, 14], [11, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 13 true = [[5, 11], [7, 14], [5, 6, 7]] := rfl
  have hn1_13 : isNormCNF [[5, 11], [7, 14], [5, 6, 7]] = true := rfl
  have hr0_14 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 14 false = [[7], [5, 11], [6, 13], [11, 13]] := rfl
  have hn0_14 : isNormCNF [[7], [5, 11], [6, 13], [11, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] 14 true = [[5, 11], [6, 13], [5, 6, 7]] := rfl
  have hn1_14 : isNormCNF [[5, 11], [6, 13], [5, 6, 7]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_677) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_677) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_677) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_677) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_677)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_676) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_677) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_677)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_680) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_680) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_680) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_680)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_679) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_680) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_680)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_682) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_682) (fg_km1_d2 hn hn0_11 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_683) (fg_km1_d2 hn hn1_11 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_682) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_682) (fg_km1_d2 hn hn0_13 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_683) (fg_km1_d2 hn hn1_13 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_683)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_682) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_682) (fg_km1_d2 hn hn0_14 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_683) (fg_km1_d2 hn hn1_14 hr1_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_683)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_685) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_685) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_686) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_686)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_685) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_685) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_686) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_686)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_688) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_688) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_689) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_689)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_K5_p_691 : FcLB (evalCNF [[5, 11], [6, 12], [11, 14], [5, 6, 7], [7, 12, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_523

theorem s_K5_p_692 : FcLB (evalCNF [[5, 11], [7, 12], [11, 13], [5, 6, 7], [6, 12, 13]]) 8 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_350

theorem s_K5_p_693 : FcLB (evalCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 5 false = [[11], [6, 7], [6, 12, 13], [7, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 5 true = [[6, 12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 6 false = [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [5, 11], [12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 6 true = [[5, 11], [7, 12, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 11], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 7 false = [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [5, 11], [12, 14], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 7 true = [[5, 11], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 11], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 11 false = [[5], [13, 14], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5], [13, 14], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 11 true = [[5, 6, 7], [6, 12, 13], [7, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6, 7], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 12 false = [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 12 true = [[5, 11], [5, 6, 7], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 11], [5, 6, 7], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 13 false = [[5, 11], [6, 12], [11, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[5, 11], [6, 12], [11, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 13 true = [[5, 11], [5, 6, 7], [7, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 11], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 14 false = [[5, 11], [7, 12], [11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[5, 11], [7, 12], [11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] 14 true = [[5, 11], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 11], [5, 6, 7], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_671) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_671) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn0_11 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_671) (fg_km1_d2 hn hn1_11 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_671) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_671) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_671)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_623) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_671) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_671)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_351)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_524)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_524)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_674) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_674) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_674)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_674) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_674)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_690)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_691)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_694 : FcLB (evalCNF [[13, 14], [6, 12, 13], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_672

theorem s_K5_p_695 : FcLB (evalCNF [[6, 7], [13, 14], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_696 : FcLB (evalCNF [[10], [6, 7], [13, 14], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_695

theorem s_K5_p_697 : FcLB (evalCNF [[5, 10], [6, 13], [13, 14], [5, 6, 7], [7, 10, 14]]) 8 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_540

theorem s_K5_p_698 : FcLB (evalCNF [[5, 10], [5, 6, 7], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_657

theorem s_K5_p_699 : FcLB (evalCNF [[5, 10], [5, 6, 7], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_698

theorem s_K5_p_700 : FcLB (evalCNF [[13], [5, 10], [5, 6, 7], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_698

theorem s_K5_p_701 : FcLB (evalCNF [[5, 6], [13, 14], [6, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_702 : FcLB (evalCNF [[13, 14], [5, 6, 7], [6, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_701

theorem s_K5_p_703 : FcLB (evalCNF [[5, 10], [6, 12], [5, 6, 7]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_704 : FcLB (evalCNF [[14], [5, 10], [6, 12], [5, 6, 7]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_703

theorem s_K5_p_705 : FcLB (evalCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]]) 10 :=
  have hn : isNormCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 5 false = [[10], [6, 7], [13, 14], [6, 12, 13]] := rfl
  have hn0_5 : isNormCNF [[10], [6, 7], [13, 14], [6, 12, 13]] = true := rfl
  have hr1_5 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 5 true = [[13, 14], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hr0_6 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 6 false = [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [5, 10], [12, 13], [13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 6 true = [[5, 10], [13, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10], [13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 7 false = [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [5, 10], [13, 14], [6, 12, 13], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 7 true = [[5, 10], [13, 14], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[5, 10], [13, 14], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 10 false = [[5], [13, 14], [6, 12, 13], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[5], [13, 14], [6, 12, 13], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 10 true = [[13, 14], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[13, 14], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 12 false = [[5, 10], [6, 13], [13, 14], [5, 6, 7], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[5, 10], [6, 13], [13, 14], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 12 true = [[5, 10], [13, 14], [5, 6, 7]] := rfl
  have hn1_12 : isNormCNF [[5, 10], [13, 14], [5, 6, 7]] = true := rfl
  have hr0_13 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 13 false = [[14], [5, 10], [6, 12], [5, 6, 7]] := rfl
  have hn0_13 : isNormCNF [[14], [5, 10], [6, 12], [5, 6, 7]] = true := rfl
  have hr1_13 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 13 true = [[5, 10], [5, 6, 7], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 10], [5, 6, 7], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 14 false = [[13], [5, 10], [5, 6, 7], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[13], [5, 10], [5, 6, 7], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] 14 true = [[5, 10], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 10], [5, 6, 7], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 10, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km4 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km4 hn hn0_5 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km5 hn hn1_10 hr0_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_696 rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km4 hn hn0_5 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km1_d2 hn hn0_12 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn1_12 hr1_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_694)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_696 rfl (le_of_ble rfl) s_K5_p_694) (fg_km2_d2 hn hn0_5 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_699) (fg_km1_d2 hn hn0_13 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn1_13 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_694)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km5 hn hn1_14 hr0_5 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_696 rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn0_14 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_694) (fg_km1_d2 hn hn1_14 hr1_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_694)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_660)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km3 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_699)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_660)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_541)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km3 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_699)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_541) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_541)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km4 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_697)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km5 hn hn0_13 hr1_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_702 rfl (le_of_ble rfl) s_K5_p_673) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_699)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_673) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km5 hn hn1_14 hr1_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_702 rfl (le_of_ble rfl) s_K5_p_673)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km3 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_699)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_697)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km5 hn hn1_14 hr0_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_704 rfl (le_of_ble rfl) s_K5_p_699) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_699) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_699)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_706 : FcLB (evalCNF [[5, 10, 11], [7, 10, 14], [11, 13, 14]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_614

theorem s_K5_p_707 : FcLB (evalCNF [[11, 14], [5, 10, 11], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_628

theorem s_K5_p_708 : FcLB (evalCNF [[6], [11, 14], [5, 10, 11], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_707

theorem s_K5_p_709 : FcLB (evalCNF [[5, 6, 7], [5, 10, 11], [7, 10, 14]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_661

theorem s_K5_p_710 : FcLB (evalCNF [[6, 13], [7, 10], [11, 13], [5, 6, 7], [5, 10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_143

theorem s_K5_p_711 : FcLB (evalCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]]) 10 :=
  have hn : isNormCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_5 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 5 false = [[6, 7], [6, 13], [10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hr1_5 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 5 true = [[6, 13], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 13], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 6 false = [[13], [5, 7], [5, 10, 11], [7, 10, 14]] := rfl
  have hn0_6 : isNormCNF [[13], [5, 7], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_6 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 6 true = [[5, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 7 false = [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [6, 13], [10, 14], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 7 true = [[6, 13], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[6, 13], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 10 false = [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [6, 13], [7, 14], [5, 6, 7], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 10 true = [[6, 13], [5, 6, 7], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[6, 13], [5, 6, 7], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 11 false = [[5, 10], [6, 13], [13, 14], [5, 6, 7], [7, 10, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [6, 13], [13, 14], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr1_11 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 11 true = [[6, 13], [5, 6, 7], [7, 10, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 13], [5, 6, 7], [7, 10, 14]] = true := rfl
  have hr0_13 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 13 false = [[6], [11, 14], [5, 10, 11], [7, 10, 14]] := rfl
  have hn0_13 : isNormCNF [[6], [11, 14], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_13 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 13 true = [[5, 6, 7], [5, 10, 11], [7, 10, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6, 7], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr0_14 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 14 false = [[6, 13], [7, 10], [11, 13], [5, 6, 7], [5, 10, 11]] := rfl
  have hn0_14 : isNormCNF [[6, 13], [7, 10], [11, 13], [5, 6, 7], [5, 10, 11]] = true := rfl
  have hr1_14 : restrictCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] 14 true = [[6, 13], [5, 6, 7], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 13], [5, 6, 7], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 10, 11, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_144)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_144)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_706) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_706) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_706) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_706) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_706)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_662) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_706) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_706)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_542) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_542)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_690)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_690) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_690)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_709)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_697) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_697)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_709) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_709)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_712 : FcLB (evalCNF [[11, 14], [5, 10, 11], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_707

theorem s_K5_p_713 : FcLB (evalCNF [[6, 12], [5, 6, 7], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_631

theorem s_K5_p_714 : FcLB (evalCNF [[6, 12], [5, 6, 7], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_713

theorem s_K5_p_715 : FcLB (evalCNF [[11], [6, 12], [5, 6, 7], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_713

theorem s_K5_p_716 : FcLB (evalCNF [[5, 7], [11, 14], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_717 : FcLB (evalCNF [[12], [5, 7], [11, 14], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_716

theorem s_K5_p_718 : FcLB (evalCNF [[5, 6], [11, 14], [5, 10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_719 : FcLB (evalCNF [[11, 14], [5, 6, 7], [5, 10, 11]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_718

theorem s_K5_p_720 : FcLB (evalCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]]) 10 :=
  have hn : isNormCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 5 false = [[6, 7], [6, 12], [10, 11], [11, 14], [7, 10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 5 true = [[6, 12], [11, 14], [7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 12], [11, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 6 false = [[12], [5, 7], [11, 14], [5, 10, 11]] := rfl
  have hn0_6 : isNormCNF [[12], [5, 7], [11, 14], [5, 10, 11]] = true := rfl
  have hr1_6 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 6 true = [[11, 14], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[11, 14], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 7 false = [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [6, 12], [11, 14], [5, 10, 11], [10, 12, 14]] = true := rfl
  have hr1_7 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 7 true = [[6, 12], [11, 14], [5, 10, 11]] := rfl
  have hn1_7 : isNormCNF [[6, 12], [11, 14], [5, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 10 false = [[5, 11], [6, 12], [11, 14], [5, 6, 7], [7, 12, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [6, 12], [11, 14], [5, 6, 7], [7, 12, 14]] = true := rfl
  have hr1_10 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 10 true = [[6, 12], [11, 14], [5, 6, 7]] := rfl
  have hn1_10 : isNormCNF [[6, 12], [11, 14], [5, 6, 7]] = true := rfl
  have hr0_11 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 11 false = [[14], [5, 10], [6, 12], [5, 6, 7]] := rfl
  have hn0_11 : isNormCNF [[14], [5, 10], [6, 12], [5, 6, 7]] = true := rfl
  have hr1_11 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 11 true = [[6, 12], [5, 6, 7], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[6, 12], [5, 6, 7], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 12 false = [[6], [11, 14], [5, 10, 11], [7, 10, 14]] := rfl
  have hn0_12 : isNormCNF [[6], [11, 14], [5, 10, 11], [7, 10, 14]] = true := rfl
  have hr1_12 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 12 true = [[11, 14], [5, 6, 7], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[11, 14], [5, 6, 7], [5, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 14 false = [[11], [6, 12], [5, 6, 7], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[11], [6, 12], [5, 6, 7], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] 14 true = [[6, 12], [5, 6, 7], [5, 10, 11]] := rfl
  have hn1_14 : isNormCNF [[6, 12], [5, 6, 7], [5, 10, 11]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 10, 11, 12, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_712)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km3 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_635)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_635) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_635)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km4 hn hn0_6 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km4 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_712)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_717 rfl (le_of_ble rfl) s_K5_p_712) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_714) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km5 hn hn1_12 hr0_6 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_717 rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_712)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km5 hn hn1_14 hr0_6 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_717 rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_712) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_712)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km3 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_543)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km3 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_714)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_691)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_691) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_691)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km5 hn hn1_12 hr0_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_704 rfl (le_of_ble rfl) s_K5_p_714) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_714) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_714)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km5 hn hn1_14 hr0_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_704 rfl (le_of_ble rfl) s_K5_p_714) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_714) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_714)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_708) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km5 hn hn1_14 hr1_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_719 rfl (le_of_ble rfl) s_K5_p_708)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_721 : FcLB (evalCNF [[5, 6, 7], [6, 12, 13], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_625

theorem s_K5_p_722 : FcLB (evalCNF [[5, 6, 7], [5, 10, 11], [7, 10, 12]]) 7 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_663

theorem s_K5_p_723 : FcLB (evalCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]]) 10 :=
  have hn : isNormCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_5 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 5 false = [[6, 7], [10, 11], [11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hr1_5 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 5 true = [[11, 13], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_5 : isNormCNF [[11, 13], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_6 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 6 false = [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [11, 13], [12, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr1_6 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 6 true = [[11, 13], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_6 : isNormCNF [[11, 13], [5, 10, 11], [7, 10, 12]] = true := rfl
  have hr0_7 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 7 false = [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [10, 12], [11, 13], [5, 10, 11], [6, 12, 13]] = true := rfl
  have hr1_7 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 7 true = [[11, 13], [5, 10, 11], [6, 12, 13]] := rfl
  have hn1_7 : isNormCNF [[11, 13], [5, 10, 11], [6, 12, 13]] = true := rfl
  have hr0_10 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 10 false = [[5, 11], [7, 12], [11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [7, 12], [11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr1_10 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 10 true = [[11, 13], [5, 6, 7], [6, 12, 13]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [5, 6, 7], [6, 12, 13]] = true := rfl
  have hr0_11 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 11 false = [[13], [5, 10], [5, 6, 7], [7, 10, 12]] := rfl
  have hn0_11 : isNormCNF [[13], [5, 10], [5, 6, 7], [7, 10, 12]] = true := rfl
  have hr1_11 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 11 true = [[5, 6, 7], [6, 12, 13], [7, 10, 12]] := rfl
  have hn1_11 : isNormCNF [[5, 6, 7], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr0_12 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 12 false = [[6, 13], [7, 10], [11, 13], [5, 6, 7], [5, 10, 11]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [7, 10], [11, 13], [5, 6, 7], [5, 10, 11]] = true := rfl
  have hr1_12 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 12 true = [[11, 13], [5, 6, 7], [5, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[11, 13], [5, 6, 7], [5, 10, 11]] = true := rfl
  have hr0_13 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 13 false = [[11], [6, 12], [5, 6, 7], [7, 10, 12]] := rfl
  have hn0_13 : isNormCNF [[11], [6, 12], [5, 6, 7], [7, 10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] 13 true = [[5, 6, 7], [5, 10, 11], [7, 10, 12]] := rfl
  have hn1_13 : isNormCNF [[5, 6, 7], [5, 10, 11], [7, 10, 12]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 10, 11, 12, 13]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_636)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_636) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km2_d2 hn hn1_5 hr1_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_722)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_665)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_665) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km2_d2 hn hn1_6 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_722)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km2_d2 hn hn1_7 hr1_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_559) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km2_d2 hn hn1_7 hr1_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_722)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_692)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_692) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_722)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_721) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_721)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_700) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_721) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_721)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_710) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_715) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_722)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_724 : FcLB (evalCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]]) 12 :=
  have hn : isNormCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_5 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 5 false = [[6, 7], [10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hr1_5 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 5 true = [[6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_5 : isNormCNF [[6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_6 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 6 false = [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn0_6 : isNormCNF [[5, 7], [12, 13], [5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr1_6 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 6 true = [[5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] := rfl
  have hn1_6 : isNormCNF [[5, 10, 11], [11, 13, 14], [7, 10, 12, 14]] = true := rfl
  have hr0_7 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 7 false = [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] := rfl
  have hn0_7 : isNormCNF [[5, 6], [5, 10, 11], [6, 12, 13], [10, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_7 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 7 true = [[5, 10, 11], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_7 : isNormCNF [[5, 10, 11], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_10 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 10 false = [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] := rfl
  have hn0_10 : isNormCNF [[5, 11], [5, 6, 7], [6, 12, 13], [7, 12, 14], [11, 13, 14]] = true := rfl
  have hr1_10 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 10 true = [[5, 6, 7], [6, 12, 13], [11, 13, 14]] := rfl
  have hn1_10 : isNormCNF [[5, 6, 7], [6, 12, 13], [11, 13, 14]] = true := rfl
  have hr0_11 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 11 false = [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn0_11 : isNormCNF [[5, 10], [13, 14], [5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr1_11 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 11 true = [[5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] := rfl
  have hn1_11 : isNormCNF [[5, 6, 7], [6, 12, 13], [7, 10, 12, 14]] = true := rfl
  have hr0_12 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 12 false = [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] := rfl
  have hn0_12 : isNormCNF [[6, 13], [5, 6, 7], [5, 10, 11], [7, 10, 14], [11, 13, 14]] = true := rfl
  have hr1_12 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 12 true = [[5, 6, 7], [5, 10, 11], [11, 13, 14]] := rfl
  have hn1_12 : isNormCNF [[5, 6, 7], [5, 10, 11], [11, 13, 14]] = true := rfl
  have hr0_13 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 13 false = [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn0_13 : isNormCNF [[6, 12], [11, 14], [5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr1_13 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 13 true = [[5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] := rfl
  have hn1_13 : isNormCNF [[5, 6, 7], [5, 10, 11], [7, 10, 12, 14]] = true := rfl
  have hr0_14 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 14 false = [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] := rfl
  have hn0_14 : isNormCNF [[11, 13], [5, 6, 7], [5, 10, 11], [6, 12, 13], [7, 10, 12]] = true := rfl
  have hr1_14 : restrictCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13], [11, 13, 14], [7, 10, 12, 14]] 14 true = [[5, 6, 7], [5, 10, 11], [6, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[5, 6, 7], [5, 10, 11], [6, 12, 13]] = true := rfl
  cnf_first_gate (vs := [5, 6, 7, 10, 11, 12, 13, 14]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_K5_p_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km3 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km3 hn hn1_12 hr0_5 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km3 hn hn1_13 hr0_5 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_641)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km1_d2 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_641) (fg_km2_d2 hn hn1_5 hr1_5 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_5 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_641)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_K5_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km3 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km3 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km3 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_670) (fg_km2_d2 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_670)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km3 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km3 hn hn1_11 hr0_7 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km3 hn hn1_12 hr0_7 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km3 hn hn1_13 hr0_7 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_560)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km1_d2 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_560) (fg_km2_d2 hn hn1_7 hr1_7 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_7 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_560)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_K5_p_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_693)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_693) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_693)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_705)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_705) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_705)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km3 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_K5_p_711)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_711) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_711)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_720) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_K5_p_723) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_K5_p_720)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_K5_p_725 : FcLB (evalCNF [[5, 6, 7], [11, 13, 14], [5, 9, 10, 11], [6, 9, 12, 13], [7, 10, 12, 14]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_724

theorem s_K5_p_726 : FcLB (evalCNF [[5, 10, 11], [6, 12, 13], [5, 6, 7, 8], [7, 10, 12, 14], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_610

theorem s_K5_p_727 : FcLB (evalCNF [[5, 9, 11], [7, 12, 14], [5, 6, 7, 8], [6, 9, 12, 13], [8, 11, 13, 14]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_439

theorem s_K5_p_728 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K5_p_729 : FcLB (evalCNF [[10], [12]]) 1 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_728

theorem s_K5_p_730 : FcLB (evalCNF [[12]]) 0 :=
  cnf_triv [[12]]

theorem s_K5_p_731 : FcLB (evalCNF [[9], [12]]) 1 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_730

theorem s_K5_p_732 : FcLB (evalCNF [[9, 10], [9, 12], [10, 12]]) 4 :=
  have hn : isNormCNF [[9, 10], [9, 12], [10, 12]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 12], [10, 12]] 9 false = [[10], [12]] := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 12], [10, 12]] 9 true = [[10, 12]] := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 12], [10, 12]] 10 false = [[9], [12]] := rfl
  have hn0_10 : isNormCNF [[9], [12]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 12], [10, 12]] 10 true = [[9, 12]] := rfl
  have hn1_10 : isNormCNF [[9, 12]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 12], [10, 12]] 12 false = [[9], [10]] := rfl
  have hn0_12 : isNormCNF [[9], [10]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 12], [10, 12]] 12 true = [[9, 10]] := rfl
  have hn1_12 : isNormCNF [[9, 10]] = true := rfl
  cnf_first_gate (vs := [9, 10, 12]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_729) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_729) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_K5_p_461) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_K5_p_461)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_729) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_729) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_461) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_461)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_731) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_731) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_K5_p_256) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_K5_p_256)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩

theorem s_K5_p_733 : FcLB (evalCNF [[9, 10], [9, 12], [10, 12, 14]]) 5 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_734 : FcLB (evalCNF [[9, 10], [9, 12, 13], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_735 : FcLB (evalCNF [[8], [9, 10], [9, 12, 13], [10, 12, 14]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_734

theorem s_K5_p_736 : FcLB (evalCNF [[8, 13], [9, 10], [9, 12, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_K5_p_737 : FcLB (evalCNF [[9, 10], [8, 13, 14], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_736

theorem s_K5_p_738 : FcLB (evalCNF [[9, 10], [10, 12], [9, 12, 13]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_739 : FcLB (evalCNF [[9, 10], [7, 10, 12], [9, 12, 13]]) 6 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_738

theorem s_K5_p_740 : FcLB (evalCNF [[9, 10], [9, 12, 13], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_739

theorem s_K5_p_741 : FcLB (evalCNF [[7, 8], [8, 13, 14], [7, 10, 12, 14]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_205

theorem s_K5_p_742 : FcLB (evalCNF [[8], [9, 10], [9, 12], [10, 12, 14]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_733

theorem s_K5_p_743 : FcLB (evalCNF [[9, 10], [9, 12], [7, 10, 12]]) 5 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_732

theorem s_K5_p_744 : FcLB (evalCNF [[9, 10], [9, 12], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_743

theorem s_K5_p_745 : FcLB (evalCNF [[7, 8], [8, 14], [7, 10, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_25

theorem s_K5_p_746 : FcLB (evalCNF [[7, 8], [8, 14], [7, 10, 12, 14]]) 6 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_745

theorem s_K5_p_747 : FcLB (evalCNF [[9], [7, 8], [8, 14], [7, 12, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_243

theorem s_K5_p_748 : FcLB (evalCNF [[9], [7, 8], [8, 14], [7, 10, 14]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_745

theorem s_K5_p_749 : FcLB (evalCNF [[8], [9, 10], [9, 12], [7, 10, 12]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_K5_p_743

end FcKernel.Certs
