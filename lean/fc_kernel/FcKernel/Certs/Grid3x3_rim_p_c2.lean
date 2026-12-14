import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_rim_p_c0
import FcKernel.Certs.Grid3x3_rim_p_c1

namespace FcKernel.Certs

theorem s_Grid3x3_rim_p_500 : FcLB (evalCNF [[10, 11], [11, 13], [13, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_498 s_Grid3x3_rim_p_499

theorem s_Grid3x3_rim_p_501 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_500

theorem s_Grid3x3_rim_p_502 : FcLB (evalCNF [[13], [12, 17], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_343

theorem s_Grid3x3_rim_p_503 : FcLB (evalCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_502

theorem s_Grid3x3_rim_p_504 : FcLB (evalCNF [[11], [13, 14], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45

theorem s_Grid3x3_rim_p_505 : FcLB (evalCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_504

theorem s_Grid3x3_rim_p_506 : FcLB (evalCNF [[19], [10, 11], [10, 12], [11, 13], [12, 17]]) 6 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_356

theorem s_Grid3x3_rim_p_507 : FcLB (evalCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_506

theorem s_Grid3x3_rim_p_508 : FcLB (evalCNF [[13], [10, 11], [10, 12], [12, 17], [17, 19]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280

theorem s_Grid3x3_rim_p_509 : FcLB (evalCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_508

theorem s_Grid3x3_rim_p_510 : FcLB (evalCNF [[11], [10, 12], [12, 17], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_488

theorem s_Grid3x3_rim_p_511 : FcLB (evalCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_510

theorem s_Grid3x3_rim_p_512 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_405

theorem s_Grid3x3_rim_p_513 : FcLB (evalCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_512

theorem s_Grid3x3_rim_p_514 : FcLB (evalCNF [[10], [11, 13], [13, 14], [14, 18], [18, 19]]) 6 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_499

theorem s_Grid3x3_rim_p_515 : FcLB (evalCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_514

theorem s_Grid3x3_rim_p_516 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 11 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 false = [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 true = [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 false = [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 true = [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 false = [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 true = [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 false = [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 false = [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 true = [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 false = [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 true = [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 false = [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 false = [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_515 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_509 rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_505 rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_505 rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_492) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_503 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_515 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_515 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_515 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_515 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_515 rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_480)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_485)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_509 rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_509 rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_490) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_507 rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_501) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_513 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_496) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_517 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_516

theorem s_Grid3x3_rim_p_518 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_517

theorem s_Grid3x3_rim_p_519 : FcLB (evalCNF [[9], [10, 11], [10, 12], [11, 13], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_495

theorem s_Grid3x3_rim_p_520 : FcLB (evalCNF [[9, 13], [10, 11], [11, 13]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_521 : FcLB (evalCNF [[12], [9, 13], [10, 11], [11, 13]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_520

theorem s_Grid3x3_rim_p_522 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [11, 13]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_523 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [11, 13], [12, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_521 s_Grid3x3_rim_p_522

theorem s_Grid3x3_rim_p_524 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [11, 13], [12, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_523

theorem s_Grid3x3_rim_p_525 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [11, 13], [12, 17], [17, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_519 s_Grid3x3_rim_p_524

theorem s_Grid3x3_rim_p_526 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_525

theorem s_Grid3x3_rim_p_527 : FcLB (evalCNF [[18], [0, 9], [9, 13], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_526

theorem s_Grid3x3_rim_p_528 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [11, 13, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_529 : FcLB (evalCNF [[14, 18], [16, 18], [11, 13, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_91

theorem s_Grid3x3_rim_p_530 : FcLB (evalCNF [[14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_528 s_Grid3x3_rim_p_529

theorem s_Grid3x3_rim_p_531 : FcLB (evalCNF [[10], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_530

theorem s_Grid3x3_rim_p_532 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_533 : FcLB (evalCNF [[14, 18], [16, 18], [9, 13, 14]]) 5 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_532

theorem s_Grid3x3_rim_p_534 : FcLB (evalCNF [[14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_21 s_Grid3x3_rim_p_533

theorem s_Grid3x3_rim_p_535 : FcLB (evalCNF [[10, 11], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_534

theorem s_Grid3x3_rim_p_536 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_531 s_Grid3x3_rim_p_535

theorem s_Grid3x3_rim_p_537 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_536

theorem s_Grid3x3_rim_p_538 : FcLB (evalCNF [[17], [0, 9], [10, 11], [10, 12], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_537

theorem s_Grid3x3_rim_p_539 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_302

theorem s_Grid3x3_rim_p_540 : FcLB (evalCNF [[14], [0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_539

theorem s_Grid3x3_rim_p_541 : FcLB (evalCNF [[17], [0, 9], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_328

theorem s_Grid3x3_rim_p_542 : FcLB (evalCNF [[10], [17], [0, 9], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_541

theorem s_Grid3x3_rim_p_543 : FcLB (evalCNF [[0], [10, 11], [10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_517

theorem s_Grid3x3_rim_p_544 : FcLB (evalCNF [[17], [0, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_214

theorem s_Grid3x3_rim_p_545 : FcLB (evalCNF [[0, 9], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_38

theorem s_Grid3x3_rim_p_546 : FcLB (evalCNF [[0, 9], [12, 17], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 12 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_544 s_Grid3x3_rim_p_545

theorem s_Grid3x3_rim_p_547 : FcLB (evalCNF [[10], [0, 9], [12, 17], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_546

theorem s_Grid3x3_rim_p_548 : FcLB (evalCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_334

theorem s_Grid3x3_rim_p_549 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_548

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_550 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 15 :=
  have hn : isNormCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 0 false = [[9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 0 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_0 : isNormCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 false = [[0], [10, 11], [10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[0], [10, 11], [10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 9 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 10 false = [[11], [12], [0, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [0, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 10 true = [[0, 9], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[0, 9], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 false = [[10], [0, 9], [12, 17], [13, 16], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hr1_11 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 11 true = [[0, 9], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]] := rfl
  have hr0_12 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 12 false = [[10], [17], [0, 9], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [0, 9], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 12 true = [[0, 9], [10, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[0, 9], [10, 11], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 false = [[0, 9], [9, 14], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 13 true = [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 false = [[18], [0, 9], [9, 13], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [0, 9], [9, 13], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 14 true = [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 false = [[0, 9], [10, 11], [10, 12], [11, 13], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [10, 11], [10, 12], [11, 13], [12, 17], [14, 18], [17, 19], [18, 19], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 16 true = [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 false = [[12], [19], [0, 9], [10, 11], [14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [0, 9], [10, 11], [14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 17 true = [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 false = [[14], [0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [0, 9], [10, 11], [10, 12], [12, 17], [16, 19], [17, 19], [11, 13, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 18 true = [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 false = [[17], [0, 9], [10, 11], [10, 12], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [0, 9], [10, 11], [10, 12], [14, 18], [16, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [9, 13, 14], [11, 13, 16], [16, 18, 19]] 19 true = [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [9, 13, 14], [11, 13, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [10, 11], [10, 12], [12, 17], [14, 18], [9, 13, 14], [11, 13, 16]] = true := rfl
  cnf_first_gate (vs := [0, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km4 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_543) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn0_0 hr0_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km2_d2 hn hn1_0 hr1_0 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn1_0 hr1_0 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn0_0 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km2_d2 hn hn1_0 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn1_0 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km2_d2 hn hn1_0 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km2_d2 hn hn0_0 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518) (fg_km2_d2 hn hn1_0 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_549) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_518)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_543) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km4 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_468) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_468) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_468)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_543) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_543) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km4 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_468) (fg_km3 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_339)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_547) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_348)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_542) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_378)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_468) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_468) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km4 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_527) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_336)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km4 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_447) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_538) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_392) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_331)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_540) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_361)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_551 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 17], [17, 19], [6, 14, 18], [9, 13, 14], [11, 13, 16], [16, 18, 19]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_550

theorem s_Grid3x3_rim_p_552 : FcLB (evalCNF [[14, 18], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_158

theorem s_Grid3x3_rim_p_553 : FcLB (evalCNF [[10, 11], [14, 18], [17, 19], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_552

theorem s_Grid3x3_rim_p_554 : FcLB (evalCNF [[14, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_555 : FcLB (evalCNF [[15, 16], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_556 : FcLB (evalCNF [[16], [14, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_29

theorem s_Grid3x3_rim_p_557 : FcLB (evalCNF [[14, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_556

theorem s_Grid3x3_rim_p_558 : FcLB (evalCNF [[19], [14, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_557

theorem s_Grid3x3_rim_p_559 : FcLB (evalCNF [[16], [17, 19]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_132

theorem s_Grid3x3_rim_p_560 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_559

theorem s_Grid3x3_rim_p_561 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_560

theorem s_Grid3x3_rim_p_562 : FcLB (evalCNF [[15, 16]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_7

theorem s_Grid3x3_rim_p_563 : FcLB (evalCNF [[18], [15, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_562

theorem s_Grid3x3_rim_p_564 : FcLB (evalCNF [[18], [19], [15, 16]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_563

theorem s_Grid3x3_rim_p_565 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 17) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_554 s_Grid3x3_rim_p_555 s_Grid3x3_rim_p_558 s_Grid3x3_rim_p_561 s_Grid3x3_rim_p_564

theorem s_Grid3x3_rim_p_566 : FcLB (evalCNF [[14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_85 s_Grid3x3_rim_p_565

theorem s_Grid3x3_rim_p_567 : FcLB (evalCNF [[14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_566

theorem s_Grid3x3_rim_p_568 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 false = [[11], [12], [16, 19], [17, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [16, 19], [17, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 10 true = [[11, 16], [12, 17], [16, 19], [17, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 16], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 11 false = [[10], [16], [12, 17], [17, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [16], [12, 17], [17, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 11 true = [[10, 12], [12, 17], [16, 19], [17, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 17], [16, 19], [17, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 12 false = [[10], [17], [11, 16], [16, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 16], [16, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 12 true = [[10, 11], [11, 16], [16, 19], [17, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 16], [16, 19], [17, 19]] = true := rfl
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 false = [[11], [19], [10, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[11], [19], [10, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 true = [[10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 16], [16, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_313 rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_306)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_316 rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_449) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_295 rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_278)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_310 rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_280)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_456 rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_307) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_448)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_569 : FcLB (evalCNF [[10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_568

theorem s_Grid3x3_rim_p_570 : FcLB (evalCNF [[14], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_569

theorem s_Grid3x3_rim_p_571 : FcLB (evalCNF [[10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_484

theorem s_Grid3x3_rim_p_572 : FcLB (evalCNF [[10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_571

theorem s_Grid3x3_rim_p_573 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [11, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_574 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_575 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15, 16]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_574

theorem s_Grid3x3_rim_p_576 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15, 16], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_573 s_Grid3x3_rim_p_575

theorem s_Grid3x3_rim_p_577 : FcLB (evalCNF [[14], [10, 11], [10, 12], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_576

theorem s_Grid3x3_rim_p_578 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_577

theorem s_Grid3x3_rim_p_579 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_580 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_579

theorem s_Grid3x3_rim_p_581 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_582 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_580 s_Grid3x3_rim_p_581

theorem s_Grid3x3_rim_p_583 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_582

theorem s_Grid3x3_rim_p_584 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_583

theorem s_Grid3x3_rim_p_585 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_586 : FcLB (evalCNF [[17], [10, 11], [10, 12], [11, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_585

theorem s_Grid3x3_rim_p_587 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_588 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_586 s_Grid3x3_rim_p_587

theorem s_Grid3x3_rim_p_589 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_588

theorem s_Grid3x3_rim_p_590 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_588

theorem s_Grid3x3_rim_p_591 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_589 s_Grid3x3_rim_p_590

theorem s_Grid3x3_rim_p_592 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_569

theorem s_Grid3x3_rim_p_593 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [11, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_594 : FcLB (evalCNF [[15, 17], [17, 19], [11, 15, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_71

theorem s_Grid3x3_rim_p_595 : FcLB (evalCNF [[15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_593 s_Grid3x3_rim_p_594

theorem s_Grid3x3_rim_p_596 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_595

theorem s_Grid3x3_rim_p_597 : FcLB (evalCNF [[10], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_596

theorem s_Grid3x3_rim_p_598 : FcLB (evalCNF [[11, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_599 : FcLB (evalCNF [[10], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_598

theorem s_Grid3x3_rim_p_600 : FcLB (evalCNF [[10, 11], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_601 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_599 s_Grid3x3_rim_p_600

theorem s_Grid3x3_rim_p_602 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [16, 18], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_601

theorem s_Grid3x3_rim_p_603 : FcLB (evalCNF [[17], [10, 11], [10, 12], [14, 18], [16, 18], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_602

theorem s_Grid3x3_rim_p_604 : FcLB (evalCNF [[10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_566

theorem s_Grid3x3_rim_p_605 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_576

theorem s_Grid3x3_rim_p_606 : FcLB (evalCNF [[18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_605

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_607 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 10 false = [[11], [12], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 10 true = [[14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 11 false = [[10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 11 true = [[10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 12 false = [[10], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 12 true = [[10, 11], [14, 18], [17, 19], [11, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [14, 18], [17, 19], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 14 false = [[18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 14 true = [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 15 false = [[10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 15 true = [[10, 11], [10, 12], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[10, 11], [10, 12], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 16 false = [[10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 16 true = [[10, 11], [10, 12], [14, 18], [17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [14, 18], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 17 false = [[19], [10, 11], [10, 12], [12, 15], [14, 18], [11, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [10, 11], [10, 12], [12, 15], [14, 18], [11, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 17 true = [[10, 11], [10, 12], [14, 18], [11, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [14, 18], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 18 false = [[14], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 18 true = [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 19 false = [[17], [10, 11], [10, 12], [14, 18], [16, 18], [11, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [10, 11], [10, 12], [14, 18], [16, 18], [11, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 19 true = [[10, 11], [10, 12], [14, 18], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [14, 18], [11, 15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km3 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_584) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km4 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_603) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_578) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_567)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_604) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_572)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_597) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_553)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km4 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_606) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_592)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km3 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_466) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_603) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_578)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_591) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_603) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_578)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km4 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_584)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_603) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_578) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_603) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_578)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_570) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_603) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_578)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_608 : FcLB (evalCNF [[9], [10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_607

theorem s_Grid3x3_rim_p_609 : FcLB (evalCNF [[9, 14], [10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_607

theorem s_Grid3x3_rim_p_610 : FcLB (evalCNF [[0, 9], [9, 14], [10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 15 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_608 s_Grid3x3_rim_p_609

theorem s_Grid3x3_rim_p_611 : FcLB (evalCNF [[0, 9], [9, 14], [10, 11], [10, 12], [17, 19], [6, 14, 18], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_610

theorem s_Grid3x3_rim_p_612 : FcLB (evalCNF [[6, 14], [13, 16], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_613 : FcLB (evalCNF [[0, 9], [6, 14], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_614 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_34

theorem s_Grid3x3_rim_p_615 : FcLB (evalCNF [[6, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_614

theorem s_Grid3x3_rim_p_616 : FcLB (evalCNF [[9], [6, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_615

theorem s_Grid3x3_rim_p_617 : FcLB (evalCNF [[0]]) 0 :=
  cnf_triv [[0]]

theorem s_Grid3x3_rim_p_618 : FcLB (evalCNF [[0, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_617

theorem s_Grid3x3_rim_p_619 : FcLB (evalCNF [[14], [0, 9]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_618

theorem s_Grid3x3_rim_p_620 : FcLB (evalCNF [[0, 9], [6, 14]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_619

theorem s_Grid3x3_rim_p_621 : FcLB (evalCNF [[13], [0, 9], [6, 14]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_620

theorem s_Grid3x3_rim_p_622 : FcLB (evalCNF [[6, 14]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_12

theorem s_Grid3x3_rim_p_623 : FcLB (evalCNF [[13], [6, 14]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_622

theorem s_Grid3x3_rim_p_624 : FcLB (evalCNF [[9], [13], [6, 14]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_623

theorem s_Grid3x3_rim_p_625 : FcLB (evalCNF [[0, 9], [6, 14], [13, 16], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_612 s_Grid3x3_rim_p_613 s_Grid3x3_rim_p_616 s_Grid3x3_rim_p_621 s_Grid3x3_rim_p_624

theorem s_Grid3x3_rim_p_626 : FcLB (evalCNF [[19], [0, 9], [6, 14], [13, 16], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_625

theorem s_Grid3x3_rim_p_627 : FcLB (evalCNF [[0, 9], [6, 14], [13, 16], [16, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_625

theorem s_Grid3x3_rim_p_628 : FcLB (evalCNF [[0, 9], [6, 14], [13, 16], [16, 19], [17, 19], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_626 s_Grid3x3_rim_p_627

theorem s_Grid3x3_rim_p_629 : FcLB (evalCNF [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_628

theorem s_Grid3x3_rim_p_630 : FcLB (evalCNF [[9], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_257

theorem s_Grid3x3_rim_p_631 : FcLB (evalCNF [[6, 18], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_257

theorem s_Grid3x3_rim_p_632 : FcLB (evalCNF [[0, 9], [6, 18], [9, 13], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_630 s_Grid3x3_rim_p_631

theorem s_Grid3x3_rim_p_633 : FcLB (evalCNF [[0, 9], [6, 18], [9, 13], [17, 19], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_632

theorem s_Grid3x3_rim_p_634 : FcLB (evalCNF [[19], [15, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_562

theorem s_Grid3x3_rim_p_635 : FcLB (evalCNF [[15, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_634

theorem s_Grid3x3_rim_p_636 : FcLB (evalCNF [[18], [15, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_635

theorem s_Grid3x3_rim_p_637 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_145 s_Grid3x3_rim_p_247 s_Grid3x3_rim_p_636 s_Grid3x3_rim_p_254 s_Grid3x3_rim_p_256

theorem s_Grid3x3_rim_p_638 : FcLB (evalCNF [[15, 16], [17, 19], [6, 14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_637

theorem s_Grid3x3_rim_p_639 : FcLB (evalCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_638

theorem s_Grid3x3_rim_p_640 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_69

theorem s_Grid3x3_rim_p_641 : FcLB (evalCNF [[13, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_642 : FcLB (evalCNF [[9], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_641

theorem s_Grid3x3_rim_p_643 : FcLB (evalCNF [[9, 13], [13, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_644 : FcLB (evalCNF [[0, 9], [9, 13], [13, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_642 s_Grid3x3_rim_p_643

theorem s_Grid3x3_rim_p_645 : FcLB (evalCNF [[0, 9], [13, 16], [16, 19], [17, 19], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_644

theorem s_Grid3x3_rim_p_646 : FcLB (evalCNF [[0, 9], [13, 16], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_645

theorem s_Grid3x3_rim_p_647 : FcLB (evalCNF [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_646

theorem s_Grid3x3_rim_p_648 : FcLB (evalCNF [[0, 9], [13, 16], [6, 14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_187

theorem s_Grid3x3_rim_p_649 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_648

theorem s_Grid3x3_rim_p_650 : FcLB (evalCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_649

theorem s_Grid3x3_rim_p_651 : FcLB (evalCNF [[19], [13, 16]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_34

theorem s_Grid3x3_rim_p_652 : FcLB (evalCNF [[13, 16], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_651

theorem s_Grid3x3_rim_p_653 : FcLB (evalCNF [[18], [13, 16], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_652

theorem s_Grid3x3_rim_p_654 : FcLB (evalCNF [[13, 16], [14, 18], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 14) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_144 s_Grid3x3_rim_p_246 s_Grid3x3_rim_p_148 s_Grid3x3_rim_p_653 s_Grid3x3_rim_p_157

theorem s_Grid3x3_rim_p_655 : FcLB (evalCNF [[14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_654

theorem s_Grid3x3_rim_p_656 : FcLB (evalCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_655

theorem s_Grid3x3_rim_p_657 : FcLB (evalCNF [[9], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_656

theorem s_Grid3x3_rim_p_658 : FcLB (evalCNF [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_215

theorem s_Grid3x3_rim_p_659 : FcLB (evalCNF [[14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_375

theorem s_Grid3x3_rim_p_660 : FcLB (evalCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_659

theorem s_Grid3x3_rim_p_661 : FcLB (evalCNF [[0, 9], [14, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_172

theorem s_Grid3x3_rim_p_662 : FcLB (evalCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_661

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_rim_p_663 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  have hn : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_0 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 false = [[9], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_0 : isNormCNF [[9], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_0 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 0 true = [[17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hr0_6 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 false = [[0, 9], [14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_6 : isNormCNF [[0, 9], [14, 18], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_6 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 6 true = [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_6 : isNormCNF [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[0], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[0], [13, 14], [17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[17, 19], [6, 14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[0, 9], [9, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[0, 9], [9, 14], [15, 16], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[0, 9], [17, 19], [6, 14, 18], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[0, 9], [6, 18], [9, 13], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_14 : isNormCNF [[0, 9], [6, 18], [9, 13], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_14 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[0, 9], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[0, 9], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[0, 9], [13, 16], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[0, 9], [13, 15], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[0, 9], [13, 15], [17, 19], [18, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 false = [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 17 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[0, 9], [6, 14], [16, 19], [17, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[0, 9], [17, 19], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [0, 9], [16, 18], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[0, 9], [6, 14, 18], [9, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [0, 6, 9, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km6 hn hn0_0 hr0_0 hr1_9 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_639 rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d1 hn hr1_0 rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_13 hr0_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_13 hr1_0 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_13 hr1_0 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_14 hr0_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_14 hr1_0 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_14 hr1_0 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_15 hr0_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_15 hr1_0 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_15 hr1_0 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_16 hr0_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_16 hr1_0 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_16 hr1_0 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_17 hr0_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_17 hr1_0 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_17 hr1_0 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_18 hr0_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_18 hr1_0 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_18 hr1_0 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn1_19 hr0_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_657) (fg_km1_d2 hn hn0_19 hr1_0 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239) (fg_km1_d2 hn hn1_19 hr1_0 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_239)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647) (fg_km4 hn hn1_6 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn0_6 hr0_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km2_d2 hn hn1_6 hr1_6 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn1_6 hr1_6 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn0_6 hr0_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_6 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_6 hr1_6 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d1 hn hr0_6 rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km2_d2 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km4 hn hn1_6 hr1_6 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km1_d2 hn hn1_19 hr0_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_660) (fg_km1_d2 hn hn0_19 hr1_6 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647) (fg_km1_d2 hn hn1_19 hr1_6 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_647)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km4 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633) (fg_km4 hn hn1_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km4 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_9 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km4 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_245) (fg_km2_d2 hn hn1_9 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km5 hn hn1_19 hr1_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_639 rfl (le_of_ble rfl) s_Grid3x3_rim_p_245)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km3 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km3 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_162)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km4 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_633)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_658) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_640)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_176)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d2 hn hn1_18 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_650) (fg_km6 hn hn0_17 hr0_17 hr1_19 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_662 rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_216) (fg_km1_d1 hn hr1_17 rfl (le_of_ble rfl) s_Grid3x3_rim_p_216)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_203) (fg_km3 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_629)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_664 : FcLB (evalCNF [[0, 9], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 14 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_663

theorem s_Grid3x3_rim_p_665 : FcLB (evalCNF [[0, 9], [10, 11], [17, 19], [6, 14, 18], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 15 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_664

theorem s_Grid3x3_rim_p_666 : FcLB (evalCNF [[9], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_423

theorem s_Grid3x3_rim_p_667 : FcLB (evalCNF [[9, 14], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_668 : FcLB (evalCNF [[17], [9, 14], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_667

theorem s_Grid3x3_rim_p_669 : FcLB (evalCNF [[9, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_670 : FcLB (evalCNF [[9, 14], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_668 s_Grid3x3_rim_p_669

theorem s_Grid3x3_rim_p_671 : FcLB (evalCNF [[9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_670

theorem s_Grid3x3_rim_p_672 : FcLB (evalCNF [[0, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_666 s_Grid3x3_rim_p_671

theorem s_Grid3x3_rim_p_673 : FcLB (evalCNF [[0, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_672

theorem s_Grid3x3_rim_p_674 : FcLB (evalCNF [[0, 9], [10, 12], [14, 18], [17, 19], [18, 19], [9, 13, 14], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_673

theorem s_Grid3x3_rim_p_675 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_676 : FcLB (evalCNF [[13], [10, 11], [10, 12], [12, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_675

theorem s_Grid3x3_rim_p_677 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [11, 13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_678 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_676 s_Grid3x3_rim_p_677

theorem s_Grid3x3_rim_p_679 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_678

theorem s_Grid3x3_rim_p_680 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_679

theorem s_Grid3x3_rim_p_681 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [13, 14], [11, 13, 15]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_676 s_Grid3x3_rim_p_677

theorem s_Grid3x3_rim_p_682 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_681

theorem s_Grid3x3_rim_p_683 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [9, 13, 14], [11, 13, 15]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_682

theorem s_Grid3x3_rim_p_684 : FcLB (evalCNF [[14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_677

theorem s_Grid3x3_rim_p_685 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [14, 18], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_684

theorem s_Grid3x3_rim_p_686 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 15], [14, 18], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_685

theorem s_Grid3x3_rim_p_687 : FcLB (evalCNF [[9], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_677

theorem s_Grid3x3_rim_p_688 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_687

theorem s_Grid3x3_rim_p_689 : FcLB (evalCNF [[14], [0, 9], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_688

theorem s_Grid3x3_rim_p_690 : FcLB (evalCNF [[9], [14], [10, 11], [10, 12], [12, 15], [11, 13, 15]]) 7 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_684

theorem s_Grid3x3_rim_p_691 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [12, 15], [14, 18], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 18) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_680 s_Grid3x3_rim_p_683 s_Grid3x3_rim_p_686 s_Grid3x3_rim_p_689 s_Grid3x3_rim_p_690

theorem s_Grid3x3_rim_p_692 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_390

theorem s_Grid3x3_rim_p_693 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 13 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_691 s_Grid3x3_rim_p_692

theorem s_Grid3x3_rim_p_694 : FcLB (evalCNF [[11, 13], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_695 : FcLB (evalCNF [[14], [11, 13]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_380

theorem s_Grid3x3_rim_p_696 : FcLB (evalCNF [[11, 13], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_695

theorem s_Grid3x3_rim_p_697 : FcLB (evalCNF [[9], [11, 13], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_696

theorem s_Grid3x3_rim_p_698 : FcLB (evalCNF [[0, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_619

theorem s_Grid3x3_rim_p_699 : FcLB (evalCNF [[13], [0, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_698

theorem s_Grid3x3_rim_p_700 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_13

theorem s_Grid3x3_rim_p_701 : FcLB (evalCNF [[9], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_700

theorem s_Grid3x3_rim_p_702 : FcLB (evalCNF [[0, 9], [11, 13], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 11) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_rim_p_694 s_Grid3x3_rim_p_0 s_Grid3x3_rim_p_697 s_Grid3x3_rim_p_699 s_Grid3x3_rim_p_701

theorem s_Grid3x3_rim_p_703 : FcLB (evalCNF [[10], [0, 9], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_702

theorem s_Grid3x3_rim_p_704 : FcLB (evalCNF [[0, 9], [10, 11], [11, 13], [14, 18], [9, 13, 14]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_702

theorem s_Grid3x3_rim_p_705 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [11, 13], [14, 18], [9, 13, 14]]) 10 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_703 s_Grid3x3_rim_p_704

theorem s_Grid3x3_rim_p_706 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [9, 13, 14], [11, 13, 15]]) 11 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_705

theorem s_Grid3x3_rim_p_707 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [14, 18], [18, 19], [9, 13, 14], [11, 13, 15]]) 12 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_706

theorem s_Grid3x3_rim_p_708 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_709 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15, 17]]) 5 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_708

theorem s_Grid3x3_rim_p_710 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13, 15], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_587 s_Grid3x3_rim_p_709

theorem s_Grid3x3_rim_p_711 : FcLB (evalCNF [[19], [10, 11], [10, 12], [11, 13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_710

theorem s_Grid3x3_rim_p_712 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13, 15]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_574

theorem s_Grid3x3_rim_p_713 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13, 15], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_677 s_Grid3x3_rim_p_712

theorem s_Grid3x3_rim_p_714 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [11, 13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_713

theorem s_Grid3x3_rim_p_715 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_711 s_Grid3x3_rim_p_714

theorem s_Grid3x3_rim_p_716 : FcLB (evalCNF [[9], [10, 11], [10, 12], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_715

theorem s_Grid3x3_rim_p_717 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_716

theorem s_Grid3x3_rim_p_718 : FcLB (evalCNF [[9], [10, 11], [10, 12], [11, 13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_713

theorem s_Grid3x3_rim_p_719 : FcLB (evalCNF [[9, 13], [10, 11], [10, 12], [11, 13, 15], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_710

theorem s_Grid3x3_rim_p_720 : FcLB (evalCNF [[0, 9], [9, 13], [10, 11], [10, 12], [11, 13, 15], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_rim_p_718 s_Grid3x3_rim_p_719

theorem s_Grid3x3_rim_p_721 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_720

theorem s_Grid3x3_rim_p_722 : FcLB (evalCNF [[0, 9], [10, 11], [10, 12], [17, 19], [9, 13, 14], [11, 13, 15], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_721

theorem s_Grid3x3_rim_p_723 : FcLB (evalCNF [[12], [10, 11], [11, 13], [13, 14], [14, 18]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_475

theorem s_Grid3x3_rim_p_724 : FcLB (evalCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]]) 7 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_723

theorem s_Grid3x3_rim_p_725 : FcLB (evalCNF [[17], [10, 11], [10, 12], [11, 13], [13, 14]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_405

theorem s_Grid3x3_rim_p_726 : FcLB (evalCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_725

theorem s_Grid3x3_rim_p_727 : FcLB (evalCNF [[13], [12, 17], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_483

theorem s_Grid3x3_rim_p_728 : FcLB (evalCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_727

theorem s_Grid3x3_rim_p_729 : FcLB (evalCNF [[12], [13, 14], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_45

theorem s_Grid3x3_rim_p_730 : FcLB (evalCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_729

theorem s_Grid3x3_rim_p_731 : FcLB (evalCNF [[17], [11, 13], [13, 14], [14, 18], [18, 19]]) 6 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_400

theorem s_Grid3x3_rim_p_732 : FcLB (evalCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_731

theorem s_Grid3x3_rim_p_733 : FcLB (evalCNF [[19], [10, 11], [10, 12], [11, 13], [12, 17]]) 6 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_410

theorem s_Grid3x3_rim_p_734 : FcLB (evalCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]]) 7 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_733

theorem s_Grid3x3_rim_p_735 : FcLB (evalCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]]) 11 :=
  have hn : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 false = [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_10 : isNormCNF [[11], [12], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 10 true = [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_10 : isNormCNF [[11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 false = [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[10], [13], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 11 true = [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_11 : isNormCNF [[10, 12], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 false = [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [17], [11, 13], [13, 14], [14, 18], [18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 12 true = [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_12 : isNormCNF [[10, 11], [11, 13], [13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 false = [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[11], [14], [10, 12], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 13 true = [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[10, 11], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 false = [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 14 true = [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 false = [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 13], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 17 true = [[10, 11], [10, 12], [11, 13], [13, 14], [14, 18], [18, 19]] := rfl
  have hr0_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 false = [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [10, 11], [10, 12], [11, 13], [12, 17]] = true := rfl
  have hr1_18 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 18 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 false = [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [10, 11], [10, 12], [11, 13], [13, 14]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18], [17, 19], [18, 19]] 19 true = [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 13], [12, 17], [13, 14], [14, 18]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 13, 14, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_730 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_730 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_730 rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_402)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_728 rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_726 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_472) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_732 rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_429)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_511 rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_417)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_726 rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_412) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_724 rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_407)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_734 rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_477) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_397)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_736 : FcLB (evalCNF [[10, 11], [10, 12], [13, 14], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_735

theorem s_Grid3x3_rim_p_737 : FcLB (evalCNF [[0], [10, 11], [10, 12], [13, 14], [14, 18], [17, 19], [18, 19], [11, 13, 15], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_736

theorem s_Grid3x3_rim_p_738 : FcLB (evalCNF [[13, 14], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_rim_p_739 : FcLB (evalCNF [[15, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_740 : FcLB (evalCNF [[18], [15, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_739

theorem s_Grid3x3_rim_p_741 : FcLB (evalCNF [[13], [18], [15, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_740

theorem s_Grid3x3_rim_p_742 : FcLB (evalCNF [[14, 18], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_743 : FcLB (evalCNF [[17], [14, 18], [18, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_742

theorem s_Grid3x3_rim_p_744 : FcLB (evalCNF [[13], [17], [14, 18], [18, 19]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_743

theorem s_Grid3x3_rim_p_745 : FcLB (evalCNF [[13, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_rim_p_746 : FcLB (evalCNF [[14], [13, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_745

theorem s_Grid3x3_rim_p_747 : FcLB (evalCNF [[14], [19], [13, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_746

theorem s_Grid3x3_rim_p_748 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_13 : isNormCNF [[14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[13], [18], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[13, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_14 : isNormCNF [[13, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[13], [17], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[13], [17], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[13, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[13, 14], [13, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_118 rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_747 rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_103) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_747 rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_741 rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_106)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_744 rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_440)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_747 rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_115 rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_104) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_747 rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_105) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_738)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_rim_p_749 : FcLB (evalCNF [[13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14]]) 9 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_rim_p_748

end FcKernel.Certs
