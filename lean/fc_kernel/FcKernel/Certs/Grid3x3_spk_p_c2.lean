import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_spk_p_c0
import FcKernel.Certs.Grid3x3_spk_p_c1

namespace FcKernel.Certs

theorem s_Grid3x3_spk_p_500 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_499

theorem s_Grid3x3_spk_p_501 : FcLB (evalCNF [[19], [9, 10], [9, 11], [10, 14], [11, 12], [12, 15], [14, 18], [15, 16]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_499

theorem s_Grid3x3_spk_p_502 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_503 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_502

theorem s_Grid3x3_spk_p_504 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_505 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_503 s_Grid3x3_spk_p_504

theorem s_Grid3x3_spk_p_506 : FcLB (evalCNF [[19], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_505

theorem s_Grid3x3_spk_p_507 : FcLB (evalCNF [[10, 14], [14, 18], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_508 : FcLB (evalCNF [[9], [10, 14], [14, 18], [18, 19]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_507

theorem s_Grid3x3_spk_p_509 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_510 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_508 s_Grid3x3_spk_p_509

theorem s_Grid3x3_spk_p_511 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_510

theorem s_Grid3x3_spk_p_512 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_506 s_Grid3x3_spk_p_511

theorem s_Grid3x3_spk_p_513 : FcLB (evalCNF [[15], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_512

theorem s_Grid3x3_spk_p_514 : FcLB (evalCNF [[9], [11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_92

theorem s_Grid3x3_spk_p_515 : FcLB (evalCNF [[9, 11], [11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_92

theorem s_Grid3x3_spk_p_516 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_514 s_Grid3x3_spk_p_515

theorem s_Grid3x3_spk_p_517 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_516

theorem s_Grid3x3_spk_p_518 : FcLB (evalCNF [[11], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_230

theorem s_Grid3x3_spk_p_519 : FcLB (evalCNF [[10], [11], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_518

theorem s_Grid3x3_spk_p_520 : FcLB (evalCNF [[10], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_179

theorem s_Grid3x3_spk_p_521 : FcLB (evalCNF [[10, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_179

theorem s_Grid3x3_spk_p_522 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_520 s_Grid3x3_spk_p_521

theorem s_Grid3x3_spk_p_523 : FcLB (evalCNF [[11], [9, 10], [10, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522

theorem s_Grid3x3_spk_p_524 : FcLB (evalCNF [[9], [14], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_470

theorem s_Grid3x3_spk_p_525 : FcLB (evalCNF [[16], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_505

theorem s_Grid3x3_spk_p_526 : FcLB (evalCNF [[10, 14], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_527 : FcLB (evalCNF [[9], [10, 14], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_526

theorem s_Grid3x3_spk_p_528 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_529 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_527 s_Grid3x3_spk_p_528

theorem s_Grid3x3_spk_p_530 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [16, 18]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_529

theorem s_Grid3x3_spk_p_531 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_525 s_Grid3x3_spk_p_530

theorem s_Grid3x3_spk_p_532 : FcLB (evalCNF [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18]]) 11 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_531

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_533 : FcLB (evalCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 14 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 9 false = [[10], [11], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 9 true = [[10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 10 false = [[9], [14], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [14], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 10 true = [[9, 11], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 11 false = [[9], [12], [10, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [10, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 11 true = [[9, 10], [10, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [10, 14], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 12 false = [[11], [9, 10], [10, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 12 true = [[9, 10], [9, 11], [10, 14], [14, 18], [15, 16], [17, 19], [16, 18, 19]] := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 14 false = [[10], [18], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[10], [18], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 14 true = [[9, 10], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 11], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 15 false = [[16], [9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]] := rfl
  have hn0_15 : isNormCNF [[16], [9, 10], [9, 11], [10, 14], [11, 12], [12, 17], [14, 18], [17, 19]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 15 true = [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 16 false = [[15], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_16 : isNormCNF [[15], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 16 true = [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 17 false = [[19], [9, 10], [9, 11], [10, 14], [11, 12], [12, 15], [14, 18], [15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [9, 10], [9, 11], [10, 14], [11, 12], [12, 15], [14, 18], [15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 17 true = [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 18 false = [[14], [9, 10], [9, 11], [11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [9, 10], [9, 11], [11, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 18 true = [[9, 10], [9, 11], [10, 14], [11, 12], [15, 16], [17, 19], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [15, 16], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 19 false = [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18]] := rfl
  have hn0_19 : isNormCNF [[17], [9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [16, 18]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] 19 true = [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_519) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_490)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_524) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_232)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_487) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_501) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_486) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_532) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_500) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_449)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_523) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_453)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_491) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_487) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_501) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_486) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_532) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_500) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_491) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_491) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_487) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_491) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_491) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_487) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_487)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km1_d2 hn hn1_18 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_513) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_477)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_501) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_501) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_486) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_486)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_517) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_476)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_534 : FcLB (evalCNF [[11, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_468

theorem s_Grid3x3_spk_p_535 : FcLB (evalCNF [[11, 12], [13, 14], [17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_534

theorem s_Grid3x3_spk_p_536 : FcLB (evalCNF [[11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_108

theorem s_Grid3x3_spk_p_537 : FcLB (evalCNF [[11], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_174

theorem s_Grid3x3_spk_p_538 : FcLB (evalCNF [[11, 12], [12, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_539 : FcLB (evalCNF [[18], [11, 12], [12, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_538

theorem s_Grid3x3_spk_p_540 : FcLB (evalCNF [[11, 12], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_541 : FcLB (evalCNF [[11, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_539 s_Grid3x3_spk_p_540

theorem s_Grid3x3_spk_p_542 : FcLB (evalCNF [[11, 12], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_541

theorem s_Grid3x3_spk_p_543 : FcLB (evalCNF [[11, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_542

theorem s_Grid3x3_spk_p_544 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_545 : FcLB (evalCNF [[13, 14], [14, 18], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_69

theorem s_Grid3x3_spk_p_546 : FcLB (evalCNF [[13, 14], [14, 18], [13, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_544 s_Grid3x3_spk_p_545

theorem s_Grid3x3_spk_p_547 : FcLB (evalCNF [[11], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_546

theorem s_Grid3x3_spk_p_548 : FcLB (evalCNF [[11, 12], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_547

theorem s_Grid3x3_spk_p_549 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_550 : FcLB (evalCNF [[12], [13, 14], [13, 15], [14, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_549

theorem s_Grid3x3_spk_p_551 : FcLB (evalCNF [[12, 15], [13, 14], [13, 15], [14, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_552 : FcLB (evalCNF [[11, 12], [12, 15], [13, 14], [13, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_550 s_Grid3x3_spk_p_551

theorem s_Grid3x3_spk_p_553 : FcLB (evalCNF [[11, 12], [13, 14], [13, 15], [14, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_552

theorem s_Grid3x3_spk_p_554 : FcLB (evalCNF [[11, 12], [13, 14], [14, 18], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_553

theorem s_Grid3x3_spk_p_555 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_556 : FcLB (evalCNF [[16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_454

theorem s_Grid3x3_spk_p_557 : FcLB (evalCNF [[16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_555 s_Grid3x3_spk_p_556

theorem s_Grid3x3_spk_p_558 : FcLB (evalCNF [[11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_557

theorem s_Grid3x3_spk_p_559 : FcLB (evalCNF [[14], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_558

theorem s_Grid3x3_spk_p_560 : FcLB (evalCNF [[11, 12], [12, 15], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_561 : FcLB (evalCNF [[14], [11, 12], [12, 15], [13, 15]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_560

theorem s_Grid3x3_spk_p_562 : FcLB (evalCNF [[11, 12], [12, 15], [13, 14], [13, 15]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_563 : FcLB (evalCNF [[11, 12], [12, 15], [13, 14], [13, 15], [14, 18]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_561 s_Grid3x3_spk_p_562

theorem s_Grid3x3_spk_p_564 : FcLB (evalCNF [[11, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_563

theorem s_Grid3x3_spk_p_565 : FcLB (evalCNF [[19], [11, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_564

theorem s_Grid3x3_spk_p_566 : FcLB (evalCNF [[14, 18], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_567 : FcLB (evalCNF [[13], [14, 18], [18, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_566

theorem s_Grid3x3_spk_p_568 : FcLB (evalCNF [[13], [17], [14, 18], [18, 19]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_567

theorem s_Grid3x3_spk_p_569 : FcLB (evalCNF [[17, 19], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_spk_p_570 : FcLB (evalCNF [[15], [17, 19], [18, 19]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_569

theorem s_Grid3x3_spk_p_571 : FcLB (evalCNF [[14], [15], [17, 19], [18, 19]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_570

theorem s_Grid3x3_spk_p_572 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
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
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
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
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_251 rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_251 rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_238) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_236) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_573 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_572

theorem s_Grid3x3_spk_p_574 : FcLB (evalCNF [[11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_573

theorem s_Grid3x3_spk_p_575 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_546

theorem s_Grid3x3_spk_p_576 : FcLB (evalCNF [[12], [13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_575

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_577 : FcLB (evalCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 false = [[12], [13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[12], [13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 true = [[13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[11], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hr1_12 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[13, 14], [14, 18], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[14], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [11, 12], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[11, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[11, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 false = [[13], [18], [11, 12], [17, 19], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[13], [18], [11, 12], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 true = [[11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[11, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[11, 12], [12, 17], [13, 14], [13, 16], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[11, 12], [13, 14], [14, 18], [17, 19], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[11, 12], [13, 14], [14, 18], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[11, 12], [13, 14], [13, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[19], [11, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [11, 12], [12, 15], [13, 14], [14, 18], [13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[11, 12], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[11, 12], [13, 14], [14, 18], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[11, 12], [13, 14], [17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[11, 12], [13, 14], [17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [11, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [11, 12], [13, 14], [14, 18], [16, 18], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[11, 12], [13, 14], [14, 18], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[11, 12], [13, 14], [14, 18], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [11, 12, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km4 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d1 hn hr1_11 rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_576) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_175)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km2_d2 hn hn1_12 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km3 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km3 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km3 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_565) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km3 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_537) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_554)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535) (fg_km2_d2 hn hn1_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_488) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_543)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_16 rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km3 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_565) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_548) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_554) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_536)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_565) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km3 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_430) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_554)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_565) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km3 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_574) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_554)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_565) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_565) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_548) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_548)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_559) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_535)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_578 : FcLB (evalCNF [[9], [11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_577

theorem s_Grid3x3_spk_p_579 : FcLB (evalCNF [[9, 10], [14, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_353

theorem s_Grid3x3_spk_p_580 : FcLB (evalCNF [[9, 10], [14, 18], [15, 17], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_579

theorem s_Grid3x3_spk_p_581 : FcLB (evalCNF [[9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_211

theorem s_Grid3x3_spk_p_582 : FcLB (evalCNF [[9], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_256

theorem s_Grid3x3_spk_p_583 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_584 : FcLB (evalCNF [[19], [9, 10], [10, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_583

theorem s_Grid3x3_spk_p_585 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_586 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_584 s_Grid3x3_spk_p_585

theorem s_Grid3x3_spk_p_587 : FcLB (evalCNF [[9, 10], [10, 14], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_586

theorem s_Grid3x3_spk_p_588 : FcLB (evalCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_587

theorem s_Grid3x3_spk_p_589 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_590 : FcLB (evalCNF [[15, 17], [17, 19], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_217

theorem s_Grid3x3_spk_p_591 : FcLB (evalCNF [[15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_589 s_Grid3x3_spk_p_590

theorem s_Grid3x3_spk_p_592 : FcLB (evalCNF [[9], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_591

theorem s_Grid3x3_spk_p_593 : FcLB (evalCNF [[9, 10], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_592

theorem s_Grid3x3_spk_p_594 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_595 : FcLB (evalCNF [[10], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_594

theorem s_Grid3x3_spk_p_596 : FcLB (evalCNF [[10, 13], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_597 : FcLB (evalCNF [[9, 10], [10, 13], [13, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_595 s_Grid3x3_spk_p_596

theorem s_Grid3x3_spk_p_598 : FcLB (evalCNF [[9, 10], [13, 15], [15, 17], [17, 19], [10, 13, 14]]) 8 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_597

theorem s_Grid3x3_spk_p_599 : FcLB (evalCNF [[9, 10], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_598

theorem s_Grid3x3_spk_p_600 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_601 : FcLB (evalCNF [[14, 18], [16, 18], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_339

theorem s_Grid3x3_spk_p_602 : FcLB (evalCNF [[14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_600 s_Grid3x3_spk_p_601

theorem s_Grid3x3_spk_p_603 : FcLB (evalCNF [[9, 10], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_602

theorem s_Grid3x3_spk_p_604 : FcLB (evalCNF [[17], [9, 10], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_603

theorem s_Grid3x3_spk_p_605 : FcLB (evalCNF [[9, 10], [10, 13], [13, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_606 : FcLB (evalCNF [[17], [9, 10], [10, 13], [13, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_605

theorem s_Grid3x3_spk_p_607 : FcLB (evalCNF [[9, 10], [10, 13], [13, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_608 : FcLB (evalCNF [[9, 10], [10, 13], [13, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_606 s_Grid3x3_spk_p_607

theorem s_Grid3x3_spk_p_609 : FcLB (evalCNF [[9, 10], [10, 13], [15, 17], [17, 19], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_608

theorem s_Grid3x3_spk_p_610 : FcLB (evalCNF [[18], [9, 10], [10, 13], [15, 17], [17, 19], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_609

theorem s_Grid3x3_spk_p_611 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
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
  have hn1_15 : isNormCNF [[13, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [13, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [13, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[13, 14], [13, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[13, 14], [13, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [13, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [13, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[13, 14], [13, 15], [15, 17], [17, 19]] := rfl
  have hr0_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [13, 14], [13, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [13, 14], [13, 15]] = true := rfl
  have hr1_19 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[13, 14], [13, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_13 hr0_13 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_571 rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_157)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_169 rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_172 rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_154) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_568 rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_239)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_169 rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_156)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_254 rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_155) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_237)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_612 : FcLB (evalCNF [[13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_611

theorem s_Grid3x3_spk_p_613 : FcLB (evalCNF [[9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_612

theorem s_Grid3x3_spk_p_614 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_591

theorem s_Grid3x3_spk_p_615 : FcLB (evalCNF [[10], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_614

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_616 : FcLB (evalCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 12 :=
  have hn : isNormCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 false = [[10], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 9 true = [[14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 false = [[9], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hr1_10 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 10 true = [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 false = [[9, 10], [10, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[9, 10], [10, 14], [14, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 13 true = [[9, 10], [14, 18], [15, 17], [17, 19], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [14, 18], [15, 17], [17, 19], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 false = [[18], [9, 10], [10, 13], [15, 17], [17, 19], [13, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [9, 10], [10, 13], [15, 17], [17, 19], [13, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 14 true = [[9, 10], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 false = [[17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[17], [9, 10], [13, 16], [14, 18], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 15 true = [[9, 10], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 false = [[9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]] := rfl
  have hn0_16 : isNormCNF [[9, 10], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19], [10, 13, 14]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 16 true = [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 17 false = [[15], [19], [9, 10], [14, 18], [10, 13, 14]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [9, 10], [14, 18], [10, 13, 14]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 17 true = [[9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [9, 10], [15, 17], [16, 19], [17, 19], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [9, 10], [15, 17], [16, 19], [17, 19], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 18 true = [[9, 10], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [9, 10], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [9, 10], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] 19 true = [[9, 10], [14, 18], [15, 17], [10, 13, 14], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [14, 18], [15, 17], [10, 13, 14], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km4 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_13 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn1_14 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn1_18 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_615) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_257)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_610) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km3 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km3 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km1_d2 hn hn1_19 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_610) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km2_d2 hn hn1_13 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km3 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km3 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_599)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_522) (fg_km2_d2 hn hn1_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_610) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_610) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_593) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_610) (fg_km1_d2 hn hn1_18 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_610) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_593) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580) (fg_km2_d2 hn hn1_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km1_d2 hn hn0_16 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588) (fg_km1_d2 hn hn1_16 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_365) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_16 rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581) (fg_km4 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km3 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_613) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_599) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_18 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_604) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_580)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_617 : FcLB (evalCNF [[11], [9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_616

theorem s_Grid3x3_spk_p_618 : FcLB (evalCNF [[12], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_258

theorem s_Grid3x3_spk_p_619 : FcLB (evalCNF [[9], [12], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_618

theorem s_Grid3x3_spk_p_620 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_621 : FcLB (evalCNF [[16, 19], [17, 19], [12, 15, 17]]) 5 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_620

theorem s_Grid3x3_spk_p_622 : FcLB (evalCNF [[16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_91 s_Grid3x3_spk_p_621

theorem s_Grid3x3_spk_p_623 : FcLB (evalCNF [[11], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_622

theorem s_Grid3x3_spk_p_624 : FcLB (evalCNF [[9, 11], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_623 s_Grid3x3_spk_p_558

theorem s_Grid3x3_spk_p_625 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_624

theorem s_Grid3x3_spk_p_626 : FcLB (evalCNF [[14], [9, 10], [9, 11], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_625

theorem s_Grid3x3_spk_p_627 : FcLB (evalCNF [[11], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_195

theorem s_Grid3x3_spk_p_628 : FcLB (evalCNF [[10], [11], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_627

theorem s_Grid3x3_spk_p_629 : FcLB (evalCNF [[13, 14], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_630 : FcLB (evalCNF [[14, 18], [16, 18], [10, 13, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_629

theorem s_Grid3x3_spk_p_631 : FcLB (evalCNF [[14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_200 s_Grid3x3_spk_p_630

theorem s_Grid3x3_spk_p_632 : FcLB (evalCNF [[9], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_631

theorem s_Grid3x3_spk_p_633 : FcLB (evalCNF [[9, 10], [9, 11], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_632 s_Grid3x3_spk_p_603

theorem s_Grid3x3_spk_p_634 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_633

theorem s_Grid3x3_spk_p_635 : FcLB (evalCNF [[17], [9, 10], [9, 11], [11, 12], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]]) 12 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_634

theorem s_Grid3x3_spk_p_636 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]]) 8 :=
  have hn : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 false = [[10], [11], [12, 15], [13, 15]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [12, 15], [13, 15]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 9 true = [[10, 13], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_9 : isNormCNF [[10, 13], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 false = [[9], [13], [11, 12], [12, 15]] := rfl
  have hn0_10 : isNormCNF [[9], [13], [11, 12], [12, 15]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 10 true = [[9, 11], [11, 12], [12, 15], [13, 15]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [12, 15], [13, 15]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 false = [[9], [12], [10, 13], [13, 15]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [10, 13], [13, 15]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 11 true = [[9, 10], [10, 13], [12, 15], [13, 15]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [10, 13], [12, 15], [13, 15]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 false = [[11], [15], [9, 10], [10, 13]] := rfl
  have hn0_12 : isNormCNF [[11], [15], [9, 10], [10, 13]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 12 true = [[9, 10], [9, 11], [10, 13], [13, 15]] := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 false = [[10], [15], [9, 11], [11, 12]] := rfl
  have hn0_13 : isNormCNF [[10], [15], [9, 11], [11, 12]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 13 true = [[9, 10], [9, 11], [11, 12], [12, 15]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [12, 15]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 false = [[12], [13], [9, 10], [9, 11]] := rfl
  have hn0_15 : isNormCNF [[12], [13], [9, 10], [9, 11]] = true := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15]] 15 true = [[9, 10], [9, 11], [10, 13], [11, 12]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 11], [10, 13], [11, 12]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 15]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn1_9 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_14 rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_1)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_10 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_130 rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_117)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_13 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_11 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn1_11 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_127 rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_114)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_13 hr0_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_12 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_121 rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_115)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_124 rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_0) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_113)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_637 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_636

theorem s_Grid3x3_spk_p_638 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_637

theorem s_Grid3x3_spk_p_639 : FcLB (evalCNF [[9, 10], [9, 11], [10, 13], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_638

theorem s_Grid3x3_spk_p_640 : FcLB (evalCNF [[18], [9, 10], [9, 11], [10, 13], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16]]) 12 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_639

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_spk_p_641 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 16 :=
  have hn : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 9 false = [[10], [11], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[10], [11], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 9 true = [[11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 false = [[9], [11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[9], [11, 12], [13, 14], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 10 true = [[9, 11], [11, 12], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[9, 11], [11, 12], [14, 18], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 false = [[9], [12], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_11 : isNormCNF [[9], [12], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 11 true = [[9, 10], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[9, 10], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 false = [[11], [9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[11], [9, 10], [14, 18], [15, 17], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 12 true = [[9, 10], [9, 11], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[9, 10], [9, 11], [14, 18], [17, 19], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 false = [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_13 : isNormCNF [[9, 10], [9, 11], [10, 14], [11, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 13 true = [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_13 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 false = [[18], [9, 10], [9, 11], [10, 13], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_14 : isNormCNF [[18], [9, 10], [9, 11], [10, 13], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_14 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 14 true = [[9, 10], [9, 11], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[9, 10], [9, 11], [11, 12], [17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 false = [[9, 10], [9, 11], [11, 12], [12, 17], [13, 16], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hr1_15 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 15 true = [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 false = [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[9, 10], [9, 11], [11, 12], [13, 15], [14, 18], [17, 19], [18, 19], [10, 13, 14], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 16 true = [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 false = [[19], [9, 10], [9, 11], [11, 12], [12, 15], [14, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [9, 10], [9, 11], [11, 12], [12, 15], [14, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 17 true = [[9, 10], [9, 11], [11, 12], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [10, 13, 14], [13, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 false = [[14], [9, 10], [9, 11], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]] := rfl
  have hn0_18 : isNormCNF [[14], [9, 10], [9, 11], [11, 12], [16, 19], [17, 19], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr1_18 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 18 true = [[9, 10], [9, 11], [11, 12], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_18 : isNormCNF [[9, 10], [9, 11], [11, 12], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 false = [[17], [9, 10], [9, 11], [11, 12], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [9, 10], [9, 11], [11, 12], [14, 18], [16, 18], [10, 13, 14], [13, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [13, 15, 16], [16, 18, 19]] 19 true = [[9, 10], [9, 11], [11, 12], [14, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]] := rfl
  have hn1_19 : isNormCNF [[9, 10], [9, 11], [11, 12], [14, 18], [10, 13, 14], [12, 15, 17], [13, 15, 16]] = true := rfl
  cnf_first_gate (vs := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_619 rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88) (fg_km2_d2 hn hn1_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn1_9 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_9 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_640 rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km4 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km2_d2 hn hn1_9 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_628 rfl (le_of_ble rfl) s_Grid3x3_spk_p_197) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_626 rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_635 rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_197) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km1_d2 hn hn1_18 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km1_d2 hn hn0_18 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_578) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_233) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km4 hn hn0_11 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_640 rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km4 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km4 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_619 rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_619 rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_619 rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_260)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_617) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_88) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km4 hn hn1_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_13 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km4 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km3 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_13 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_18 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km3 hn hn0_18 hr0_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_13 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km1_d2 hn hn1_19 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km3 hn hn0_19 hr0_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_533) (fg_km2_d2 hn hn1_13 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km4 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_640 rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_640 rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_640 rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km3 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km3 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km3 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_446) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km3 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km3 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_338) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_626 rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_635 rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_215) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_635 rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_151) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_45)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_spk_p_642 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [16, 18, 19], [4, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 4) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_641

theorem s_Grid3x3_spk_p_643 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [14, 18], [17, 19], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16], [7, 16, 18, 19]]) 18 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_642

theorem s_Grid3x3_spk_p_644 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [17, 19], [6, 14, 18], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16], [7, 16, 18, 19]]) 19 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_643

theorem s_Grid3x3_spk_p_645 : FcLB (evalCNF [[9, 10], [9, 11], [11, 12], [6, 14, 18], [8, 17, 19], [10, 13, 14], [12, 15, 17], [4, 13, 15, 16], [7, 16, 18, 19]]) 20 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_644

theorem s_Grid3x3_spk_p_646 : FcLB (evalCNF [[8, 17], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_647 : FcLB (evalCNF [[8, 17], [11, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_648 : FcLB (evalCNF [[17], [15, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_104

theorem s_Grid3x3_spk_p_649 : FcLB (evalCNF [[8, 17], [15, 16]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_648

theorem s_Grid3x3_spk_p_650 : FcLB (evalCNF [[12], [8, 17], [15, 16]]) 4 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_649

theorem s_Grid3x3_spk_p_651 : FcLB (evalCNF [[17], [11, 12]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_299

theorem s_Grid3x3_spk_p_652 : FcLB (evalCNF [[8, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_651

theorem s_Grid3x3_spk_p_653 : FcLB (evalCNF [[15], [8, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_652

theorem s_Grid3x3_spk_p_654 : FcLB (evalCNF [[8, 17]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_185

theorem s_Grid3x3_spk_p_655 : FcLB (evalCNF [[15], [8, 17]]) 2 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_654

theorem s_Grid3x3_spk_p_656 : FcLB (evalCNF [[12], [15], [8, 17]]) 3 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_655

theorem s_Grid3x3_spk_p_657 : FcLB (evalCNF [[8, 17], [11, 12], [15, 16], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 11) (v2 := 16) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_646 s_Grid3x3_spk_p_647 s_Grid3x3_spk_p_650 s_Grid3x3_spk_p_653 s_Grid3x3_spk_p_656

theorem s_Grid3x3_spk_p_658 : FcLB (evalCNF [[18], [8, 17], [11, 12], [15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_657

theorem s_Grid3x3_spk_p_659 : FcLB (evalCNF [[8, 17], [11, 12], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_657

theorem s_Grid3x3_spk_p_660 : FcLB (evalCNF [[6, 18], [8, 17], [11, 12], [15, 16], [16, 18], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_658 s_Grid3x3_spk_p_659

theorem s_Grid3x3_spk_p_661 : FcLB (evalCNF [[6, 18], [8, 17], [11, 12], [16, 18], [12, 15, 17], [13, 15, 16]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_660

theorem s_Grid3x3_spk_p_662 : FcLB (evalCNF [[11, 12], [17, 19], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_663 : FcLB (evalCNF [[11, 12], [13, 15], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_664 : FcLB (evalCNF [[11, 12], [17, 19]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_466

theorem s_Grid3x3_spk_p_665 : FcLB (evalCNF [[15], [11, 12], [17, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_664

theorem s_Grid3x3_spk_p_666 : FcLB (evalCNF [[12], [13, 15]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_37

theorem s_Grid3x3_spk_p_667 : FcLB (evalCNF [[11, 12], [13, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_666

theorem s_Grid3x3_spk_p_668 : FcLB (evalCNF [[17], [11, 12], [13, 15]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_667

theorem s_Grid3x3_spk_p_669 : FcLB (evalCNF [[15], [17], [11, 12]]) 3 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_460

theorem s_Grid3x3_spk_p_670 : FcLB (evalCNF [[11, 12], [13, 15], [17, 19], [12, 15, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 19) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_662 s_Grid3x3_spk_p_663 s_Grid3x3_spk_p_665 s_Grid3x3_spk_p_668 s_Grid3x3_spk_p_669

theorem s_Grid3x3_spk_p_671 : FcLB (evalCNF [[18], [11, 12], [13, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_670

theorem s_Grid3x3_spk_p_672 : FcLB (evalCNF [[11, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_670

theorem s_Grid3x3_spk_p_673 : FcLB (evalCNF [[6, 18], [11, 12], [13, 15], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_671 s_Grid3x3_spk_p_672

theorem s_Grid3x3_spk_p_674 : FcLB (evalCNF [[6, 18], [11, 12], [13, 15], [18, 19], [8, 17, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_673

theorem s_Grid3x3_spk_p_675 : FcLB (evalCNF [[6, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_676 : FcLB (evalCNF [[6, 18], [13, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_677 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_75

theorem s_Grid3x3_spk_p_678 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_677

theorem s_Grid3x3_spk_p_679 : FcLB (evalCNF [[6, 18], [13, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_79

theorem s_Grid3x3_spk_p_680 : FcLB (evalCNF [[19], [6, 18], [13, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_679

theorem s_Grid3x3_spk_p_681 : FcLB (evalCNF [[6, 18]]) 1 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_31

theorem s_Grid3x3_spk_p_682 : FcLB (evalCNF [[19], [6, 18]]) 2 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_681

theorem s_Grid3x3_spk_p_683 : FcLB (evalCNF [[16], [19], [6, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_682

theorem s_Grid3x3_spk_p_684 : FcLB (evalCNF [[6, 18], [13, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 13) (v2 := 17) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_675 s_Grid3x3_spk_p_676 s_Grid3x3_spk_p_678 s_Grid3x3_spk_p_680 s_Grid3x3_spk_p_683

theorem s_Grid3x3_spk_p_685 : FcLB (evalCNF [[12], [6, 18], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_684

theorem s_Grid3x3_spk_p_686 : FcLB (evalCNF [[6, 18], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_684

theorem s_Grid3x3_spk_p_687 : FcLB (evalCNF [[6, 18], [11, 12], [12, 17], [13, 16], [17, 19], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_685 s_Grid3x3_spk_p_686

theorem s_Grid3x3_spk_p_688 : FcLB (evalCNF [[6, 18], [11, 12], [12, 17], [13, 16], [8, 17, 19], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_687

theorem s_Grid3x3_spk_p_689 : FcLB (evalCNF [[6, 18], [15, 16], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_690 : FcLB (evalCNF [[6, 18], [8, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_691 : FcLB (evalCNF [[6, 18], [15, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_191

theorem s_Grid3x3_spk_p_692 : FcLB (evalCNF [[19], [6, 18], [15, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_691

theorem s_Grid3x3_spk_p_693 : FcLB (evalCNF [[8]]) 0 :=
  cnf_triv [[8]]

theorem s_Grid3x3_spk_p_694 : FcLB (evalCNF [[8, 19]]) 1 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_693

theorem s_Grid3x3_spk_p_695 : FcLB (evalCNF [[18], [8, 19]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_694

theorem s_Grid3x3_spk_p_696 : FcLB (evalCNF [[6, 18], [8, 19]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_695

theorem s_Grid3x3_spk_p_697 : FcLB (evalCNF [[16], [6, 18], [8, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_696

theorem s_Grid3x3_spk_p_698 : FcLB (evalCNF [[16], [6, 18]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_681

theorem s_Grid3x3_spk_p_699 : FcLB (evalCNF [[16], [19], [6, 18]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_698

theorem s_Grid3x3_spk_p_700 : FcLB (evalCNF [[6, 18], [8, 19], [15, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 15) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_689 s_Grid3x3_spk_p_690 s_Grid3x3_spk_p_692 s_Grid3x3_spk_p_697 s_Grid3x3_spk_p_699

theorem s_Grid3x3_spk_p_701 : FcLB (evalCNF [[12], [6, 18], [8, 19], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_700

theorem s_Grid3x3_spk_p_702 : FcLB (evalCNF [[6, 18], [8, 19], [12, 15], [15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_700

theorem s_Grid3x3_spk_p_703 : FcLB (evalCNF [[6, 18], [8, 19], [11, 12], [12, 15], [15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_701 s_Grid3x3_spk_p_702

theorem s_Grid3x3_spk_p_704 : FcLB (evalCNF [[6, 18], [8, 19], [11, 12], [12, 15], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_703

theorem s_Grid3x3_spk_p_705 : FcLB (evalCNF [[18], [13, 16]]) 2 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_63

theorem s_Grid3x3_spk_p_706 : FcLB (evalCNF [[6, 18], [13, 16]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_705

theorem s_Grid3x3_spk_p_707 : FcLB (evalCNF [[19], [6, 18], [13, 16]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_706

theorem s_Grid3x3_spk_p_708 : FcLB (evalCNF [[6, 18], [8, 19], [13, 16], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 8) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_676 s_Grid3x3_spk_p_690 s_Grid3x3_spk_p_707 s_Grid3x3_spk_p_697 s_Grid3x3_spk_p_699

theorem s_Grid3x3_spk_p_709 : FcLB (evalCNF [[6, 18], [13, 16], [8, 17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_708

theorem s_Grid3x3_spk_p_710 : FcLB (evalCNF [[6, 18], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_709

theorem s_Grid3x3_spk_p_711 : FcLB (evalCNF [[15, 17], [16, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_712 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_589 s_Grid3x3_spk_p_711

theorem s_Grid3x3_spk_p_713 : FcLB (evalCNF [[15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_712

theorem s_Grid3x3_spk_p_714 : FcLB (evalCNF [[6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_713

theorem s_Grid3x3_spk_p_715 : FcLB (evalCNF [[11], [6, 18], [15, 17], [8, 17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_714

theorem s_Grid3x3_spk_p_716 : FcLB (evalCNF [[6, 18], [11, 12], [12, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_539 s_Grid3x3_spk_p_540

theorem s_Grid3x3_spk_p_717 : FcLB (evalCNF [[6, 18], [11, 12], [12, 17], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_716

theorem s_Grid3x3_spk_p_718 : FcLB (evalCNF [[6, 18], [11, 12], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_717

theorem s_Grid3x3_spk_p_719 : FcLB (evalCNF [[6, 18], [11, 12], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_718

theorem s_Grid3x3_spk_p_720 : FcLB (evalCNF [[6, 18], [15, 16], [15, 17], [17, 19], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_218 s_Grid3x3_spk_p_219

theorem s_Grid3x3_spk_p_721 : FcLB (evalCNF [[6, 18], [17, 19], [16, 18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_722 : FcLB (evalCNF [[6, 18], [17, 19]]) 3 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_682

theorem s_Grid3x3_spk_p_723 : FcLB (evalCNF [[16], [6, 18], [17, 19]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_722

theorem s_Grid3x3_spk_p_724 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [16, 18, 19]]) 7 :=
  cnf_f1_pair_cc (v1 := 15) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_spk_p_721 s_Grid3x3_spk_p_222 s_Grid3x3_spk_p_723 s_Grid3x3_spk_p_227 s_Grid3x3_spk_p_228

theorem s_Grid3x3_spk_p_725 : FcLB (evalCNF [[6, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_720 s_Grid3x3_spk_p_724

theorem s_Grid3x3_spk_p_726 : FcLB (evalCNF [[6, 18], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_725

theorem s_Grid3x3_spk_p_727 : FcLB (evalCNF [[6, 18], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_726

theorem s_Grid3x3_spk_p_728 : FcLB (evalCNF [[6, 18], [15, 16], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_729 : FcLB (evalCNF [[12], [6, 18], [15, 16], [16, 18]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_728

theorem s_Grid3x3_spk_p_730 : FcLB (evalCNF [[6, 18], [12, 15], [15, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_731 : FcLB (evalCNF [[6, 18], [11, 12], [12, 15], [15, 16], [16, 18]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_729 s_Grid3x3_spk_p_730

theorem s_Grid3x3_spk_p_732 : FcLB (evalCNF [[6, 18], [11, 12], [15, 16], [16, 18], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_731

theorem s_Grid3x3_spk_p_733 : FcLB (evalCNF [[6, 18], [11, 12], [15, 16], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_732

theorem s_Grid3x3_spk_p_734 : FcLB (evalCNF [[6, 18], [11, 12], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_733

theorem s_Grid3x3_spk_p_735 : FcLB (evalCNF [[11, 12], [15, 16], [8, 17, 19], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_469

theorem s_Grid3x3_spk_p_736 : FcLB (evalCNF [[11, 12], [8, 17, 19], [12, 15, 17], [13, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_735

theorem s_Grid3x3_spk_p_737 : FcLB (evalCNF [[15, 17], [16, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_738 : FcLB (evalCNF [[15, 17], [16, 19], [8, 17, 19], [13, 15, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_spk_p_555 s_Grid3x3_spk_p_737

theorem s_Grid3x3_spk_p_739 : FcLB (evalCNF [[16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_738

theorem s_Grid3x3_spk_p_740 : FcLB (evalCNF [[11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_739

theorem s_Grid3x3_spk_p_741 : FcLB (evalCNF [[6], [11, 12], [16, 19], [8, 17, 19], [12, 15, 17], [13, 15, 16]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_740

theorem s_Grid3x3_spk_p_742 : FcLB (evalCNF [[11, 12], [15, 16], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_743 : FcLB (evalCNF [[8, 17], [11, 12], [12, 15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_spk_p_744 : FcLB (evalCNF [[11, 12], [15, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_105

theorem s_Grid3x3_spk_p_745 : FcLB (evalCNF [[17], [11, 12], [15, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_744

theorem s_Grid3x3_spk_p_746 : FcLB (evalCNF [[8, 17]]) 1 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_693

theorem s_Grid3x3_spk_p_747 : FcLB (evalCNF [[12], [8, 17]]) 2 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_746

theorem s_Grid3x3_spk_p_748 : FcLB (evalCNF [[8, 17], [11, 12]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_747

theorem s_Grid3x3_spk_p_749 : FcLB (evalCNF [[15], [8, 17], [11, 12]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_spk_p_748

end FcKernel.Certs
