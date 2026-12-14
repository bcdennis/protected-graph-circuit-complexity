import FcKernel.CertHelpers
import FcKernel.Certs.Grid3x3_x4_0_c0
import FcKernel.Certs.Grid3x3_x4_0_c1

namespace FcKernel.Certs

theorem s_Grid3x3_x4_0_500 : FcLB (evalCNF [[8, 9], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_499

theorem s_Grid3x3_x4_0_501 : FcLB (evalCNF [[12], [8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_499

theorem s_Grid3x3_x4_0_502 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_503 : FcLB (evalCNF [[19], [8, 9], [9, 14], [14, 18]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_502

theorem s_Grid3x3_x4_0_504 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_505 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_503 s_Grid3x3_x4_0_504

theorem s_Grid3x3_x4_0_506 : FcLB (evalCNF [[12], [8, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_505

theorem s_Grid3x3_x4_0_507 : FcLB (evalCNF [[12, 17], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_508 : FcLB (evalCNF [[14], [12, 17], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_507

theorem s_Grid3x3_x4_0_509 : FcLB (evalCNF [[12, 17], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_510 : FcLB (evalCNF [[9, 14], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_508 s_Grid3x3_x4_0_509

theorem s_Grid3x3_x4_0_511 : FcLB (evalCNF [[8, 9], [9, 14], [12, 17], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_510

theorem s_Grid3x3_x4_0_512 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_506 s_Grid3x3_x4_0_511

theorem s_Grid3x3_x4_0_513 : FcLB (evalCNF [[11], [8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_512

theorem s_Grid3x3_x4_0_514 : FcLB (evalCNF [[14], [8, 9], [10, 12], [11, 15], [12, 15], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_92

theorem s_Grid3x3_x4_0_515 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [12, 15], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_92

theorem s_Grid3x3_x4_0_516 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [12, 15], [14, 18], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_514 s_Grid3x3_x4_0_515

theorem s_Grid3x3_x4_0_517 : FcLB (evalCNF [[19], [8, 9], [9, 14], [10, 12], [11, 15], [12, 15], [14, 18], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_516

theorem s_Grid3x3_x4_0_518 : FcLB (evalCNF [[9], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_230

theorem s_Grid3x3_x4_0_519 : FcLB (evalCNF [[9], [18], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_518

theorem s_Grid3x3_x4_0_520 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 15], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_179

theorem s_Grid3x3_x4_0_521 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_179

theorem s_Grid3x3_x4_0_522 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_520 s_Grid3x3_x4_0_521

theorem s_Grid3x3_x4_0_523 : FcLB (evalCNF [[9], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522

theorem s_Grid3x3_x4_0_524 : FcLB (evalCNF [[14], [19], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_470

theorem s_Grid3x3_x4_0_525 : FcLB (evalCNF [[15], [8, 9], [9, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_505

theorem s_Grid3x3_x4_0_526 : FcLB (evalCNF [[15, 17], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_527 : FcLB (evalCNF [[14], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_526

theorem s_Grid3x3_x4_0_528 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_529 : FcLB (evalCNF [[9, 14], [14, 18], [15, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_527 s_Grid3x3_x4_0_528

theorem s_Grid3x3_x4_0_530 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_529

theorem s_Grid3x3_x4_0_531 : FcLB (evalCNF [[8, 9], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_525 s_Grid3x3_x4_0_530

theorem s_Grid3x3_x4_0_532 : FcLB (evalCNF [[10], [8, 9], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_531

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_533 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]]) 14 :=
  have hn : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 8 false = [[9], [10, 11], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hr1_8 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 8 true = [[9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 9 false = [[8], [14], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [10, 12], [11, 15], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 9 true = [[10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 10 false = [[12], [8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 10 true = [[8, 9], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 11 false = [[15], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[15], [8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 11 true = [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 12 false = [[10], [8, 9], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [8, 9], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 12 true = [[8, 9], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 14 false = [[9], [18], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 14 true = [[8, 9], [10, 12], [11, 15], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [10, 12], [11, 15], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 15 false = [[11], [8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[11], [8, 9], [9, 14], [10, 12], [12, 17], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 15 true = [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [8, 10, 11]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [18, 19], [8, 10, 11]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 17 false = [[19], [8, 9], [9, 14], [10, 12], [11, 15], [12, 15], [14, 18], [8, 10, 11]] := rfl
  have hn0_17 : isNormCNF [[19], [8, 9], [9, 14], [10, 12], [11, 15], [12, 15], [14, 18], [8, 10, 11]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 17 true = [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [18, 19], [8, 10, 11]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [18, 19], [8, 10, 11]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 18 false = [[14], [19], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 18 true = [[8, 9], [9, 14], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 15], [17, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 19 false = [[17], [18], [8, 9], [9, 14], [10, 12], [11, 15], [8, 10, 11]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [8, 9], [9, 14], [10, 12], [11, 15], [8, 10, 11]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] 19 true = [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [8, 10, 11], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [8, 10, 11], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_18 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn1_19 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_523) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453) (fg_km1_d2 hn hn1_19 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_453)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_501) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_486) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_491) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_487) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_532) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_500) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn1_9 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_449)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_491) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_487) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_491) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_487)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_501) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_501) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_486) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_486)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn0_10 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn1_10 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_501) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_486) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_491) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_491) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_487) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_487)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_491) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_487) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn0_12 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn1_12 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_12 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_532) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_500) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km2_d2 hn hn1_14 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_519) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_490) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_472)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_513) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477) (fg_km1_d2 hn hn1_19 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_477)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_517) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_476)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_524) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232) (fg_km1_d2 hn hn1_19 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_232)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_534 : FcLB (evalCNF [[8, 9], [10, 12], [8, 10, 11], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_468

theorem s_Grid3x3_x4_0_535 : FcLB (evalCNF [[8, 9], [10, 12], [16, 19], [8, 10, 11], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_534

theorem s_Grid3x3_x4_0_536 : FcLB (evalCNF [[8, 9], [10, 12], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_108

theorem s_Grid3x3_x4_0_537 : FcLB (evalCNF [[9], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_174

theorem s_Grid3x3_x4_0_538 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_539 : FcLB (evalCNF [[17], [8, 9], [8, 10], [10, 12]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_538

theorem s_Grid3x3_x4_0_540 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [12, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_541 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [12, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_539 s_Grid3x3_x4_0_540

theorem s_Grid3x3_x4_0_542 : FcLB (evalCNF [[8, 9], [8, 10], [10, 12], [17, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_541

theorem s_Grid3x3_x4_0_543 : FcLB (evalCNF [[8, 9], [10, 12], [17, 19], [8, 10, 11], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_542

theorem s_Grid3x3_x4_0_544 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [11, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_545 : FcLB (evalCNF [[16, 19], [17, 19], [11, 15, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_69

theorem s_Grid3x3_x4_0_546 : FcLB (evalCNF [[16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_544 s_Grid3x3_x4_0_545

theorem s_Grid3x3_x4_0_547 : FcLB (evalCNF [[9], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_546

theorem s_Grid3x3_x4_0_548 : FcLB (evalCNF [[8, 9], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_547

theorem s_Grid3x3_x4_0_549 : FcLB (evalCNF [[11, 16], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_550 : FcLB (evalCNF [[8], [11, 16], [16, 19], [17, 19]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_549

theorem s_Grid3x3_x4_0_551 : FcLB (evalCNF [[8, 11], [11, 16], [16, 19], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_552 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_550 s_Grid3x3_x4_0_551

theorem s_Grid3x3_x4_0_553 : FcLB (evalCNF [[8, 9], [11, 16], [16, 19], [17, 19], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_552

theorem s_Grid3x3_x4_0_554 : FcLB (evalCNF [[8, 9], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_553

theorem s_Grid3x3_x4_0_555 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [11, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_556 : FcLB (evalCNF [[10, 12], [12, 15], [11, 15, 16]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_454

theorem s_Grid3x3_x4_0_557 : FcLB (evalCNF [[10, 12], [12, 15], [8, 10, 11], [11, 15, 16]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_555 s_Grid3x3_x4_0_556

theorem s_Grid3x3_x4_0_558 : FcLB (evalCNF [[8, 9], [10, 12], [12, 15], [8, 10, 11], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_557

theorem s_Grid3x3_x4_0_559 : FcLB (evalCNF [[19], [8, 9], [10, 12], [12, 15], [8, 10, 11], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_558

theorem s_Grid3x3_x4_0_560 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_561 : FcLB (evalCNF [[19], [8, 9], [8, 11], [11, 16]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_560

theorem s_Grid3x3_x4_0_562 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16], [16, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_563 : FcLB (evalCNF [[8, 9], [8, 11], [11, 16], [16, 19], [17, 19]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_561 s_Grid3x3_x4_0_562

theorem s_Grid3x3_x4_0_564 : FcLB (evalCNF [[8, 9], [8, 11], [16, 19], [17, 19], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_563

theorem s_Grid3x3_x4_0_565 : FcLB (evalCNF [[12], [8, 9], [8, 11], [16, 19], [17, 19], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_564

theorem s_Grid3x3_x4_0_566 : FcLB (evalCNF [[12, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_567 : FcLB (evalCNF [[16], [12, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_566

theorem s_Grid3x3_x4_0_568 : FcLB (evalCNF [[10], [16], [12, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_567

theorem s_Grid3x3_x4_0_569 : FcLB (evalCNF [[10, 12], [12, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_570 : FcLB (evalCNF [[11], [10, 12], [12, 17]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_569

theorem s_Grid3x3_x4_0_571 : FcLB (evalCNF [[11], [19], [10, 12], [12, 17]]) 4 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_570

theorem s_Grid3x3_x4_0_572 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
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
  have hr0_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 false = [[11], [19], [10, 12], [12, 17]] := rfl
  have hn0_16 : isNormCNF [[11], [19], [10, 12], [12, 17]] = true := rfl
  have hr1_16 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 16 true = [[10, 11], [10, 12], [12, 17], [17, 19]] := rfl
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hn1_17 : isNormCNF [[10, 11], [10, 12], [11, 16], [16, 19]] = true := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_251 rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_236) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_251 rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_238)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_573 : FcLB (evalCNF [[10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_572

theorem s_Grid3x3_x4_0_574 : FcLB (evalCNF [[8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_573

theorem s_Grid3x3_x4_0_575 : FcLB (evalCNF [[10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_546

theorem s_Grid3x3_x4_0_576 : FcLB (evalCNF [[8], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_575

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_577 : FcLB (evalCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 12 :=
  have hn : isNormCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 8 false = [[9], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hr1_8 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 8 true = [[10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_8 : isNormCNF [[10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 9 false = [[8], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 9 true = [[10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_9 : isNormCNF [[10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 10 false = [[12], [8, 9], [8, 11], [16, 19], [17, 19], [11, 15, 16]] := rfl
  have hn0_10 : isNormCNF [[12], [8, 9], [8, 11], [16, 19], [17, 19], [11, 15, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 10 true = [[8, 9], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 11 false = [[8, 9], [8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]] := rfl
  have hn0_11 : isNormCNF [[8, 9], [8, 10], [10, 12], [15, 16], [16, 19], [17, 19], [12, 15, 17]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 11 true = [[8, 9], [10, 12], [16, 19], [17, 19], [12, 15, 17]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [10, 12], [16, 19], [17, 19], [12, 15, 17]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 12 false = [[10], [8, 9], [15, 17], [16, 19], [17, 19], [11, 15, 16]] := rfl
  have hn0_12 : isNormCNF [[10], [8, 9], [15, 17], [16, 19], [17, 19], [11, 15, 16]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 12 true = [[8, 9], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 15 false = [[8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]] := rfl
  have hn0_15 : isNormCNF [[8, 9], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19], [8, 10, 11]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 15 true = [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 16 false = [[19], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[19], [8, 9], [10, 12], [11, 15], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 16 true = [[8, 9], [10, 12], [17, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [10, 12], [17, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 17 false = [[19], [8, 9], [10, 12], [12, 15], [8, 10, 11], [11, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [8, 9], [10, 12], [12, 15], [8, 10, 11], [11, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 17 true = [[8, 9], [10, 12], [16, 19], [8, 10, 11], [11, 15, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [10, 12], [16, 19], [8, 10, 11], [11, 15, 16]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 19 false = [[16], [17], [8, 9], [10, 12], [8, 10, 11]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [8, 9], [10, 12], [8, 10, 11]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] 19 true = [[8, 9], [10, 12], [8, 10, 11], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [10, 12], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 15, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d1 hn hr1_9 rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_565) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km3 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_12 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km3 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km3 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn1_8 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn1_8 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km1_d2 hn hn1_19 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km3 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_537) (fg_km2_d2 hn hn1_8 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_11 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn1_12 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn1_15 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn1_16 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn1_17 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn1_19 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_576) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175) (fg_km1_d2 hn hn1_19 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_175)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_565) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_565) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_565) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_548) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km1_d2 hn hn1_15 hr0_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_565) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_548)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_565) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_548) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km3 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_430) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km4 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_554)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_554) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn0_15 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km2_d2 hn hn1_15 hr1_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535) (fg_km2_d2 hn hn1_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_x4_0_574) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536) (fg_km4 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_536)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_488) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_543)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km1_d2 hn hn1_19 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_559) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_535)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_578 : FcLB (evalCNF [[14], [8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 13 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_577

theorem s_Grid3x3_x4_0_579 : FcLB (evalCNF [[14, 18], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_353

theorem s_Grid3x3_x4_0_580 : FcLB (evalCNF [[10, 11], [14, 18], [17, 19], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_579

theorem s_Grid3x3_x4_0_581 : FcLB (evalCNF [[14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_211

theorem s_Grid3x3_x4_0_582 : FcLB (evalCNF [[14], [10, 11], [10, 12], [16, 19], [17, 19], [11, 15, 16], [12, 15, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_256

theorem s_Grid3x3_x4_0_583 : FcLB (evalCNF [[14, 18], [17, 19], [18, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_584 : FcLB (evalCNF [[12], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_583

theorem s_Grid3x3_x4_0_585 : FcLB (evalCNF [[12, 17], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_586 : FcLB (evalCNF [[10, 12], [12, 17], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_584 s_Grid3x3_x4_0_585

theorem s_Grid3x3_x4_0_587 : FcLB (evalCNF [[10, 12], [14, 18], [17, 19], [18, 19], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_586

theorem s_Grid3x3_x4_0_588 : FcLB (evalCNF [[10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_587

theorem s_Grid3x3_x4_0_589 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15], [11, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_590 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15, 16]]) 5 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_217

theorem s_Grid3x3_x4_0_591 : FcLB (evalCNF [[10, 11], [10, 12], [11, 15, 16], [12, 15, 17]]) 7 :=
  cnf_split2 (v := 17) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_589 s_Grid3x3_x4_0_590

theorem s_Grid3x3_x4_0_592 : FcLB (evalCNF [[14], [10, 11], [10, 12], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_591

theorem s_Grid3x3_x4_0_593 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_592

theorem s_Grid3x3_x4_0_594 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_595 : FcLB (evalCNF [[18], [10, 11], [10, 12], [11, 16]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_594

theorem s_Grid3x3_x4_0_596 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_597 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_595 s_Grid3x3_x4_0_596

theorem s_Grid3x3_x4_0_598 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [14, 18], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_597

theorem s_Grid3x3_x4_0_599 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_598

theorem s_Grid3x3_x4_0_600 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [11, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_601 : FcLB (evalCNF [[15, 17], [17, 19], [11, 15, 16]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_339

theorem s_Grid3x3_x4_0_602 : FcLB (evalCNF [[15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_600 s_Grid3x3_x4_0_601

theorem s_Grid3x3_x4_0_603 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_602

theorem s_Grid3x3_x4_0_604 : FcLB (evalCNF [[10], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_603

theorem s_Grid3x3_x4_0_605 : FcLB (evalCNF [[11, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_606 : FcLB (evalCNF [[10], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_605

theorem s_Grid3x3_x4_0_607 : FcLB (evalCNF [[10, 11], [11, 16], [14, 18], [16, 18]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_608 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [14, 18], [16, 18]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_606 s_Grid3x3_x4_0_607

theorem s_Grid3x3_x4_0_609 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [16, 18], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_608

theorem s_Grid3x3_x4_0_610 : FcLB (evalCNF [[17], [10, 11], [10, 12], [14, 18], [16, 18], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_609

theorem s_Grid3x3_x4_0_611 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]]) 8 :=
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
  have hn1_16 : isNormCNF [[10, 11], [10, 12], [12, 17], [17, 19]] = true := rfl
  have hr0_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 false = [[12], [19], [10, 11], [11, 16]] := rfl
  have hn0_17 : isNormCNF [[12], [19], [10, 11], [11, 16]] = true := rfl
  have hr1_17 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 17 true = [[10, 11], [10, 12], [11, 16], [16, 19]] := rfl
  have hr0_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 false = [[16], [17], [10, 11], [10, 12]] := rfl
  have hn0_19 : isNormCNF [[16], [17], [10, 11], [10, 12]] = true := rfl
  have hr1_19 : restrictCNF [[10, 11], [10, 12], [11, 16], [12, 17], [16, 19], [17, 19]] 19 true = [[10, 11], [10, 12], [11, 16], [12, 17]] := rfl
  have hn1_19 : isNormCNF [[10, 11], [10, 12], [11, 16], [12, 17]] = true := rfl
  cnf_first_gate (vs := [10, 11, 12, 16, 17, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_169 rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_10 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_10 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_169 rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_156)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_11 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_568 rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_239)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_12 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn1_12 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn1_12 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_12 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_172 rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_155)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_16 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_571 rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157) (fg_km1_d2 hn hn1_19 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_157)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_254 rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_154) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237) (fg_km1_d2 hn hn1_19 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_237)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_612 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [17, 19], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_611

theorem s_Grid3x3_x4_0_613 : FcLB (evalCNF [[10, 11], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_612

theorem s_Grid3x3_x4_0_614 : FcLB (evalCNF [[10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_591

theorem s_Grid3x3_x4_0_615 : FcLB (evalCNF [[18], [10, 11], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17]]) 9 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_614

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_616 : FcLB (evalCNF [[10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 12 :=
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
  cnf_first_gate (vs := [10, 11, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_15 rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km3 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581) (fg_km1_d2 hn hn0_15 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_599) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581) (fg_km1_d2 hn hn1_17 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km4 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_610) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_593) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581) (fg_km1_d2 hn hn1_19 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_581)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km2_d2 hn hn0_11 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588) (fg_km1_d2 hn hn1_15 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_11 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_365) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588) (fg_km1_d2 hn hn1_19 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_588)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn1_12 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km1_d2 hn hn1_15 hr0_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km1_d2 hn hn0_15 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km2_d2 hn hn1_12 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km1_d2 hn hn1_19 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_604) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580) (fg_km1_d2 hn hn1_19 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_580)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km1_d2 hn hn1_15 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km4 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d1 hn hr1_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km1_d2 hn hn1_19 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_615) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_257)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km4 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km3 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_15 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km4 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km1_d2 hn hn1_19 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_613) (fg_km2_d2 hn hn1_15 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_610) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_593)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_16 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km4 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km1_d2 hn hn1_19 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_522) (fg_km2_d2 hn hn1_16 hr1_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_610) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_593)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km4 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_599)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_610) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_593) (fg_km2_d2 hn hn1_17 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_610) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_593)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km1_d2 hn hn1_19 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_582) (fg_km2_d2 hn hn1_18 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_610) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_593)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_617 : FcLB (evalCNF [[9], [10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_616

theorem s_Grid3x3_x4_0_618 : FcLB (evalCNF [[8], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_258

theorem s_Grid3x3_x4_0_619 : FcLB (evalCNF [[8], [14], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_618

theorem s_Grid3x3_x4_0_620 : FcLB (evalCNF [[10, 11], [10, 12], [12, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_621 : FcLB (evalCNF [[10, 12], [12, 15], [8, 10, 11]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_620

theorem s_Grid3x3_x4_0_622 : FcLB (evalCNF [[10, 12], [12, 15], [8, 10, 11], [11, 15, 16]]) 7 :=
  cnf_split2 (v := 16) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_91 s_Grid3x3_x4_0_621

theorem s_Grid3x3_x4_0_623 : FcLB (evalCNF [[9], [10, 12], [12, 15], [8, 10, 11], [11, 15, 16]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_622

theorem s_Grid3x3_x4_0_624 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [12, 15], [8, 10, 11], [11, 15, 16]]) 10 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_623 s_Grid3x3_x4_0_558

theorem s_Grid3x3_x4_0_625 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [12, 15], [14, 18], [8, 10, 11], [11, 15, 16]]) 11 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_624

theorem s_Grid3x3_x4_0_626 : FcLB (evalCNF [[19], [8, 9], [9, 14], [10, 12], [12, 15], [14, 18], [8, 10, 11], [11, 15, 16]]) 12 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_625

theorem s_Grid3x3_x4_0_627 : FcLB (evalCNF [[9], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_195

theorem s_Grid3x3_x4_0_628 : FcLB (evalCNF [[9], [18], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]]) 12 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_627

theorem s_Grid3x3_x4_0_629 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_630 : FcLB (evalCNF [[15, 17], [17, 19], [16, 18, 19]]) 5 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_629

theorem s_Grid3x3_x4_0_631 : FcLB (evalCNF [[15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_200 s_Grid3x3_x4_0_630

theorem s_Grid3x3_x4_0_632 : FcLB (evalCNF [[14], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_631

theorem s_Grid3x3_x4_0_633 : FcLB (evalCNF [[9, 14], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_632 s_Grid3x3_x4_0_603

theorem s_Grid3x3_x4_0_634 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_633

theorem s_Grid3x3_x4_0_635 : FcLB (evalCNF [[10], [8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_634

theorem s_Grid3x3_x4_0_636 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]]) 8 :=
  have hn : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 false = [[9], [11], [14, 18], [16, 18]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [16, 18]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 8 true = [[9, 14], [11, 16], [14, 18], [16, 18]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 false = [[8], [14], [11, 16], [16, 18]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [11, 16], [16, 18]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 9 true = [[8, 11], [11, 16], [14, 18], [16, 18]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [11, 16], [14, 18], [16, 18]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 false = [[8], [16], [9, 14], [14, 18]] := rfl
  have hn0_11 : isNormCNF [[8], [16], [9, 14], [14, 18]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 11 true = [[8, 9], [9, 14], [14, 18], [16, 18]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [14, 18], [16, 18]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 false = [[9], [18], [8, 11], [11, 16]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 11], [11, 16]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 14 true = [[8, 9], [8, 11], [11, 16], [16, 18]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 11], [11, 16], [16, 18]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 false = [[11], [18], [8, 9], [9, 14]] := rfl
  have hn0_16 : isNormCNF [[11], [18], [8, 9], [9, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 16 true = [[8, 9], [8, 11], [9, 14], [14, 18]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 11], [9, 14], [14, 18]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 false = [[14], [16], [8, 9], [8, 11]] := rfl
  have hn0_18 : isNormCNF [[14], [16], [8, 9], [8, 11]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 16], [14, 18], [16, 18]] 18 true = [[8, 9], [8, 11], [9, 14], [11, 16]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 16]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 16, 18]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_16 hr0_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_121 rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_115)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_127 rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn1_9 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_114) (fg_km2_d2 hn hn1_9 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_14 rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_11 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn1_11 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_0) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_16 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_124 rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn1_14 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_1) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_16 hr0_16 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_130 rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km2_d2 hn hn0_16 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117) (fg_km1_d2 hn hn0_18 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_113) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_117)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_637 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [14, 18], [16, 18], [11, 15, 16]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_636

theorem s_Grid3x3_x4_0_638 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [16, 18], [8, 10, 11], [11, 15, 16]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_637

theorem s_Grid3x3_x4_0_639 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [14, 18], [16, 18], [8, 10, 11], [11, 15, 16]]) 11 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_638

theorem s_Grid3x3_x4_0_640 : FcLB (evalCNF [[17], [8, 9], [9, 14], [10, 12], [14, 18], [16, 18], [8, 10, 11], [11, 15, 16]]) 12 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_639

set_option maxHeartbeats 4000000 in
theorem s_Grid3x3_x4_0_641 : FcLB (evalCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]]) 16 :=
  have hn : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 8 false = [[9], [10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [10, 11], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 8 true = [[9, 14], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [10, 12], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 9 false = [[8], [14], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [10, 12], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 9 true = [[10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_9 : isNormCNF [[10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 10 false = [[12], [8, 9], [8, 11], [9, 14], [14, 18], [17, 19], [11, 15, 16], [16, 18, 19]] := rfl
  have hn0_10 : isNormCNF [[12], [8, 9], [8, 11], [9, 14], [14, 18], [17, 19], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 10 true = [[8, 9], [9, 14], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [9, 14], [14, 18], [17, 19], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 11 false = [[8, 9], [8, 10], [9, 14], [10, 12], [14, 18], [15, 16], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hr1_11 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 11 true = [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 12 false = [[10], [8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]] := rfl
  have hn0_12 : isNormCNF [[10], [8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 12 true = [[8, 9], [9, 14], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [16, 18, 19]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 14 false = [[9], [18], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 14 true = [[8, 9], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] = true := rfl
  have hr0_15 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 15 false = [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] := rfl
  have hn0_15 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 16], [12, 17], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 15 true = [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [16, 18, 19]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 16 false = [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn0_16 : isNormCNF [[8, 9], [9, 14], [10, 12], [11, 15], [14, 18], [17, 19], [18, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 16 true = [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [12, 15, 17]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [12, 15, 17]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 17 false = [[19], [8, 9], [9, 14], [10, 12], [12, 15], [14, 18], [8, 10, 11], [11, 15, 16]] := rfl
  have hn0_17 : isNormCNF [[19], [8, 9], [9, 14], [10, 12], [12, 15], [14, 18], [8, 10, 11], [11, 15, 16]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 17 true = [[8, 9], [9, 14], [10, 12], [14, 18], [8, 10, 11], [11, 15, 16], [16, 18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [8, 10, 11], [11, 15, 16], [16, 18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 18 false = [[14], [8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [8, 9], [10, 12], [16, 19], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 18 true = [[8, 9], [9, 14], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [9, 14], [10, 12], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 19 false = [[17], [8, 9], [9, 14], [10, 12], [14, 18], [16, 18], [8, 10, 11], [11, 15, 16]] := rfl
  have hn0_19 : isNormCNF [[17], [8, 9], [9, 14], [10, 12], [14, 18], [16, 18], [8, 10, 11], [11, 15, 16]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [9, 14], [10, 12], [14, 18], [17, 19], [8, 10, 11], [11, 15, 16], [12, 15, 17], [16, 18, 19]] 19 true = [[8, 9], [9, 14], [10, 12], [14, 18], [8, 10, 11], [11, 15, 16], [12, 15, 17]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [9, 14], [10, 12], [14, 18], [8, 10, 11], [11, 15, 16], [12, 15, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88) (fg_km2_d2 hn hn1_8 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km1_d2 hn hn1_14 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_15 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km2_d2 hn hn1_8 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_15 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_16 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km2_d2 hn hn1_8 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km1_d2 hn hn1_17 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km2_d2 hn hn1_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_8 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_617) (fg_km2_d2 hn hn0_8 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_88) (fg_km2_d2 hn hn1_8 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_619 rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_12 hr0_9 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_619 rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_9 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_619 rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km4 hn hn0_9 hr0_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_619 rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_640 rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_260) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km4 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_12 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_635 rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km2_d2 hn hn0_10 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_628 rfl (le_of_ble rfl) s_Grid3x3_x4_0_197) (fg_km2_d2 hn hn0_10 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km4 hn hn0_10 hr0_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_10 hr1_10 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_15 hr1_10 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km4 hn hn0_10 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_626 rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km2_d2 hn hn0_10 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km1_d2 hn hn0_17 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215) (fg_km2_d2 hn hn1_10 hr1_10 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_10 hr0_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km2_d2 hn hn1_10 hr1_10 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_10 hr1_10 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_10 hr0_10 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_640 rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km2_d2 hn hn0_10 hr0_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_10 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_215) (fg_km2_d2 hn hn1_10 hr1_10 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km3 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km3 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_15 hr0_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km3 hn hn1_15 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km3 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_18 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km1_d2 hn hn1_19 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km3 hn hn0_19 hr0_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_446) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_635 rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km2_d2 hn hn0_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km4 hn hn0_12 hr0_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_12 hr1_12 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_15 hr1_12 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km4 hn hn0_12 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_635 rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km2_d2 hn hn0_12 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_12 hr0_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_12 hr0_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km1_d2 hn hn0_18 hr1_12 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km1_d2 hn hn1_18 hr1_12 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_12 hr0_12 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_640 rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km2_d2 hn hn0_12 hr0_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_12 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_45) (fg_km2_d2 hn hn1_12 hr1_12 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km4 hn hn0_14 hr0_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km4 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_626 rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km2_d2 hn hn1_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_640 rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_197) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_15 hr1_15 hr0_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km3 hn hn1_16 hr0_15 hr1_16 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_17 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km3 hn hn0_17 hr0_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km1_d2 hn hn1_18 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km3 hn hn0_19 hr0_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_338) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km3 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn1_16 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_18 hr0_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km1_d2 hn hn1_18 hr0_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn1_16 hr1_16 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_16 hr1_16 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn0_16 hr0_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km3 hn hn0_19 hr0_16 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_533) (fg_km2_d2 hn hn1_16 hr1_16 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_17 hr0_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km2_d2 hn hn1_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_640 rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_151) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_19 hr0_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_578) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_233) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_112)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_642 : FcLB (evalCNF [[8, 9], [10, 12], [14, 18], [17, 19], [8, 10, 11], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 17 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_641

theorem s_Grid3x3_x4_0_643 : FcLB (evalCNF [[8, 9], [10, 12], [17, 19], [5, 14, 18], [8, 10, 11], [9, 13, 14], [12, 15, 17], [16, 18, 19], [11, 13, 15, 16]]) 18 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_642

theorem s_Grid3x3_x4_0_644 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_645 : FcLB (evalCNF [[17], [8, 9], [8, 11], [11, 15]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_644

theorem s_Grid3x3_x4_0_646 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_647 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_645 s_Grid3x3_x4_0_646

theorem s_Grid3x3_x4_0_648 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15], [15, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_647

theorem s_Grid3x3_x4_0_649 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_650 : FcLB (evalCNF [[18], [8, 9], [8, 11], [9, 14]]) 5 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_649

theorem s_Grid3x3_x4_0_651 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [14, 18], [18, 19]]) 7 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_650 s_Grid3x3_x4_0_5

theorem s_Grid3x3_x4_0_652 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [14, 18], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_651

theorem s_Grid3x3_x4_0_653 : FcLB (evalCNF [[8, 11], [11, 15], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_654 : FcLB (evalCNF [[9], [8, 11], [11, 15], [15, 17]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_653

theorem s_Grid3x3_x4_0_655 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_656 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [15, 17]]) 7 :=
  cnf_split2 (v := 14) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_654 s_Grid3x3_x4_0_655

theorem s_Grid3x3_x4_0_657 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17]]) 8 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_656

theorem s_Grid3x3_x4_0_658 : FcLB (evalCNF [[8, 11], [11, 15], [15, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_659 : FcLB (evalCNF [[19], [8, 11], [11, 15], [15, 17]]) 5 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_658

theorem s_Grid3x3_x4_0_660 : FcLB (evalCNF [[8, 11], [11, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_661 : FcLB (evalCNF [[8, 11], [11, 15], [15, 17], [17, 19], [18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_659 s_Grid3x3_x4_0_660

theorem s_Grid3x3_x4_0_662 : FcLB (evalCNF [[8, 11], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_661

theorem s_Grid3x3_x4_0_663 : FcLB (evalCNF [[9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_481

theorem s_Grid3x3_x4_0_664 : FcLB (evalCNF [[11, 15], [15, 17], [17, 19]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_665 : FcLB (evalCNF [[8], [11, 15], [15, 17], [17, 19]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_664

theorem s_Grid3x3_x4_0_666 : FcLB (evalCNF [[8, 11], [11, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_667 : FcLB (evalCNF [[8, 9], [8, 11], [11, 15], [15, 17], [17, 19]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_665 s_Grid3x3_x4_0_666

theorem s_Grid3x3_x4_0_668 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [15, 17], [17, 19]]) 8 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_667

theorem s_Grid3x3_x4_0_669 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [18, 19]]) 8 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_495

theorem s_Grid3x3_x4_0_670 : FcLB (evalCNF [[9], [8, 11], [11, 15], [15, 17], [17, 19]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_666

theorem s_Grid3x3_x4_0_671 : FcLB (evalCNF [[9], [18], [8, 11], [11, 15], [15, 17], [17, 19]]) 7 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_670

theorem s_Grid3x3_x4_0_672 : FcLB (evalCNF [[14], [8, 9], [8, 11], [11, 15], [15, 17]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_646

theorem s_Grid3x3_x4_0_673 : FcLB (evalCNF [[14], [19], [8, 9], [8, 11], [11, 15], [15, 17]]) 7 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_672

theorem s_Grid3x3_x4_0_674 : FcLB (evalCNF [[15], [9, 14], [14, 18], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_387

theorem s_Grid3x3_x4_0_675 : FcLB (evalCNF [[8], [15], [9, 14], [14, 18], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_674

theorem s_Grid3x3_x4_0_676 : FcLB (evalCNF [[9], [14, 18], [15, 17], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_528

theorem s_Grid3x3_x4_0_677 : FcLB (evalCNF [[9], [11], [14, 18], [15, 17], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_676

theorem s_Grid3x3_x4_0_678 : FcLB (evalCNF [[14], [11, 15], [15, 17], [17, 19], [18, 19]]) 6 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_480

theorem s_Grid3x3_x4_0_679 : FcLB (evalCNF [[8], [14], [11, 15], [15, 17], [17, 19], [18, 19]]) 7 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_678

theorem s_Grid3x3_x4_0_680 : FcLB (evalCNF [[11], [8, 9], [9, 14], [14, 18], [18, 19]]) 6 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_423

theorem s_Grid3x3_x4_0_681 : FcLB (evalCNF [[11], [17], [8, 9], [9, 14], [14, 18], [18, 19]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_680

theorem s_Grid3x3_x4_0_682 : FcLB (evalCNF [[18], [8, 9], [8, 11], [9, 14], [11, 15]]) 6 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_494

theorem s_Grid3x3_x4_0_683 : FcLB (evalCNF [[17], [18], [8, 9], [8, 11], [9, 14], [11, 15]]) 7 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_682

theorem s_Grid3x3_x4_0_684 : FcLB (evalCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 8 false = [[9], [11], [14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn0_8 : isNormCNF [[9], [11], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 8 true = [[9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_8 : isNormCNF [[9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 9 false = [[8], [14], [11, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [11, 15], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 9 true = [[8, 11], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_9 : isNormCNF [[8, 11], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 11 false = [[8], [15], [9, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn0_11 : isNormCNF [[8], [15], [9, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 11 true = [[8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [18, 19]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [9, 14], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 false = [[9], [18], [8, 11], [11, 15], [15, 17], [17, 19]] := rfl
  have hn0_14 : isNormCNF [[9], [18], [8, 11], [11, 15], [15, 17], [17, 19]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 14 true = [[8, 9], [8, 11], [11, 15], [15, 17], [17, 19], [18, 19]] := rfl
  have hr0_15 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 false = [[11], [17], [8, 9], [9, 14], [14, 18], [18, 19]] := rfl
  have hn0_15 : isNormCNF [[11], [17], [8, 9], [9, 14], [14, 18], [18, 19]] = true := rfl
  have hr1_15 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 15 true = [[8, 9], [8, 11], [9, 14], [14, 18], [17, 19], [18, 19]] := rfl
  have hn1_15 : isNormCNF [[8, 9], [8, 11], [9, 14], [14, 18], [17, 19], [18, 19]] = true := rfl
  have hr0_17 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 false = [[15], [19], [8, 9], [8, 11], [9, 14], [14, 18]] := rfl
  have hn0_17 : isNormCNF [[15], [19], [8, 9], [8, 11], [9, 14], [14, 18]] = true := rfl
  have hr1_17 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 17 true = [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [18, 19]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [18, 19]] = true := rfl
  have hr0_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 false = [[14], [19], [8, 9], [8, 11], [11, 15], [15, 17]] := rfl
  have hn0_18 : isNormCNF [[14], [19], [8, 9], [8, 11], [11, 15], [15, 17]] = true := rfl
  have hr1_18 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 18 true = [[8, 9], [8, 11], [9, 14], [11, 15], [15, 17], [17, 19]] := rfl
  have hn1_18 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 15], [15, 17], [17, 19]] = true := rfl
  have hr0_19 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 false = [[17], [18], [8, 9], [8, 11], [9, 14], [11, 15]] := rfl
  have hn0_19 : isNormCNF [[17], [18], [8, 9], [8, 11], [9, 14], [11, 15]] = true := rfl
  have hr1_19 : restrictCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 19 true = [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17]] := rfl
  have hn1_19 : isNormCNF [[8, 9], [8, 11], [9, 14], [11, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [8, 9, 11, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_679 rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_677 rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn1_8 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_681 rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km2_d2 hn hn0_8 hr0_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km1_d2 hn hn0_15 hr1_8 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn1_8 hr1_8 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_8 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_677 rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn0_8 hr0_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_8 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_677 rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn0_8 hr0_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km1_d2 hn hn0_18 hr1_8 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km1_d2 hn hn1_18 hr1_8 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_683 rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km2_d2 hn hn0_8 hr0_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_8 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_663) (fg_km2_d2 hn hn1_8 hr1_8 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_679 rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn1_9 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_9 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_679 rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km1_d2 hn hn0_15 hr1_9 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km1_d2 hn hn1_15 hr1_9 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_9 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_679 rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_9 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_679 rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn0_9 hr0_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km1_d2 hn hn0_18 hr1_9 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km1_d2 hn hn1_18 hr1_9 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_683 rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km2_d2 hn hn0_9 hr0_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_9 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_662) (fg_km2_d2 hn hn1_9 hr1_9 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_14 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_11 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km2_d2 hn hn1_11 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_15 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_681 rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km2_d2 hn hn0_11 hr0_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km1_d2 hn hn0_15 hr1_11 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km2_d2 hn hn1_11 hr1_11 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_675 rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km2_d2 hn hn0_11 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km1_d2 hn hn0_17 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km1_d2 hn hn1_17 hr1_11 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_673 rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km2_d2 hn hn0_11 hr0_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km1_d2 hn hn0_18 hr1_11 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km2_d2 hn hn1_11 hr1_11 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_11 hr0_11 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_683 rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km2_d2 hn hn0_11 hr0_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_11 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_530) (fg_km2_d2 hn hn1_11 hr1_11 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_14 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn1_18 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_14 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_671 rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648) (fg_km1_d2 hn hn1_19 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_648)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_15 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_681 rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km1_d2 hn hn1_17 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_15 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_681 rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km1_d2 hn hn1_18 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_683 rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_652) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_673 rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km2_d2 hn hn1_17 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_683 rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_669) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_683 rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_668) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_657)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_685 : FcLB (evalCNF [[8, 9], [8, 11], [14, 18], [15, 17], [17, 19], [18, 19], [9, 13, 14], [11, 13, 15]]) 12 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_684

theorem s_Grid3x3_x4_0_686 : FcLB (evalCNF [[8, 9], [8, 11], [14, 18], [15, 17], [17, 19], [9, 13, 14], [16, 18, 19], [11, 13, 15, 16]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_685

theorem s_Grid3x3_x4_0_687 : FcLB (evalCNF [[8, 9], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_688 : FcLB (evalCNF [[13, 16], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_689 : FcLB (evalCNF [[14], [8, 9]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_299

theorem s_Grid3x3_x4_0_690 : FcLB (evalCNF [[8, 9], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_689

theorem s_Grid3x3_x4_0_691 : FcLB (evalCNF [[13], [8, 9], [14, 18]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_690

theorem s_Grid3x3_x4_0_692 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_36

theorem s_Grid3x3_x4_0_693 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_692

theorem s_Grid3x3_x4_0_694 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 18) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_693

theorem s_Grid3x3_x4_0_695 : FcLB (evalCNF [[9], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_694

theorem s_Grid3x3_x4_0_696 : FcLB (evalCNF [[9], [14, 18]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_278

theorem s_Grid3x3_x4_0_697 : FcLB (evalCNF [[9], [13], [14, 18]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_696

theorem s_Grid3x3_x4_0_698 : FcLB (evalCNF [[8, 9], [13, 16], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 16) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_687 s_Grid3x3_x4_0_688 s_Grid3x3_x4_0_691 s_Grid3x3_x4_0_695 s_Grid3x3_x4_0_697

theorem s_Grid3x3_x4_0_699 : FcLB (evalCNF [[8, 9], [14, 18], [9, 13, 14], [13, 15, 16]]) 8 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_698

theorem s_Grid3x3_x4_0_700 : FcLB (evalCNF [[8, 9], [14, 18], [15, 17], [9, 13, 14], [13, 15, 16]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_699

theorem s_Grid3x3_x4_0_701 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_702 : FcLB (evalCNF [[9], [13, 16], [14, 18], [16, 18]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_701

theorem s_Grid3x3_x4_0_703 : FcLB (evalCNF [[13, 16], [14, 18], [16, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_704 : FcLB (evalCNF [[8, 9], [13, 16], [14, 18], [16, 18], [9, 13, 14]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_702 s_Grid3x3_x4_0_703

theorem s_Grid3x3_x4_0_705 : FcLB (evalCNF [[8, 9], [13, 16], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_706 : FcLB (evalCNF [[13, 16], [14, 18], [9, 13, 14]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_707 : FcLB (evalCNF [[13], [8, 9]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_299

theorem s_Grid3x3_x4_0_708 : FcLB (evalCNF [[8, 9], [13, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_707

theorem s_Grid3x3_x4_0_709 : FcLB (evalCNF [[14], [8, 9], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_708

theorem s_Grid3x3_x4_0_710 : FcLB (evalCNF [[13], [14, 18]]) 2 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_27

theorem s_Grid3x3_x4_0_711 : FcLB (evalCNF [[13, 16], [14, 18]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_710

theorem s_Grid3x3_x4_0_712 : FcLB (evalCNF [[9], [13, 16], [14, 18]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_711

theorem s_Grid3x3_x4_0_713 : FcLB (evalCNF [[13]]) 0 :=
  cnf_triv [[13]]

theorem s_Grid3x3_x4_0_714 : FcLB (evalCNF [[13, 16]]) 1 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_713

theorem s_Grid3x3_x4_0_715 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_714

theorem s_Grid3x3_x4_0_716 : FcLB (evalCNF [[9], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_715

theorem s_Grid3x3_x4_0_717 : FcLB (evalCNF [[8, 9], [13, 16], [14, 18], [9, 13, 14]]) 7 :=
  cnf_f1_pair_cc (v1 := 18) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Grid3x3_x4_0_705 s_Grid3x3_x4_0_706 s_Grid3x3_x4_0_709 s_Grid3x3_x4_0_712 s_Grid3x3_x4_0_716

theorem s_Grid3x3_x4_0_718 : FcLB (evalCNF [[8, 9], [13, 16], [14, 18], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_split2 (v := 19) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_704 s_Grid3x3_x4_0_717

theorem s_Grid3x3_x4_0_719 : FcLB (evalCNF [[8, 9], [14, 18], [9, 13, 14], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_718

theorem s_Grid3x3_x4_0_720 : FcLB (evalCNF [[14, 18], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_721 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_722 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_723 : FcLB (evalCNF [[13, 14], [13, 15], [15, 17], [17, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_724 : FcLB (evalCNF [[13, 15], [15, 17], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_725 : FcLB (evalCNF [[13, 14], [14, 18], [17, 19], [18, 19]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_726 : FcLB (evalCNF [[13, 14], [14, 18]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_727 : FcLB (evalCNF [[19], [13, 14], [14, 18]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_726

theorem s_Grid3x3_x4_0_728 : FcLB (evalCNF [[15], [19], [13, 14], [14, 18]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_727

theorem s_Grid3x3_x4_0_729 : FcLB (evalCNF [[17, 19], [18, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_730 : FcLB (evalCNF [[14], [17, 19], [18, 19]]) 3 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_729

theorem s_Grid3x3_x4_0_731 : FcLB (evalCNF [[14], [15], [17, 19], [18, 19]]) 4 :=
  cnf_pin1 (v := 15) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_730

theorem s_Grid3x3_x4_0_732 : FcLB (evalCNF [[13, 14], [13, 15]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_733 : FcLB (evalCNF [[17], [13, 14], [13, 15]]) 3 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_732

theorem s_Grid3x3_x4_0_734 : FcLB (evalCNF [[17], [18], [13, 14], [13, 15]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_733

theorem s_Grid3x3_x4_0_735 : FcLB (evalCNF [[15, 17], [17, 19]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_736 : FcLB (evalCNF [[13], [15, 17], [17, 19]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_735

theorem s_Grid3x3_x4_0_737 : FcLB (evalCNF [[13], [18], [15, 17], [17, 19]]) 4 :=
  cnf_pin1 (v := 18) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_736

theorem s_Grid3x3_x4_0_738 : FcLB (evalCNF [[13, 15], [15, 17]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_Grid3x3_x4_0_739 : FcLB (evalCNF [[19], [13, 15], [15, 17]]) 3 :=
  cnf_pin1 (v := 19) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_738

theorem s_Grid3x3_x4_0_740 : FcLB (evalCNF [[14], [19], [13, 15], [15, 17]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_739

theorem s_Grid3x3_x4_0_741 : FcLB (evalCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]]) 8 :=
  have hn : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] = true := rfl
  have hr0_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 false = [[14], [15], [17, 19], [18, 19]] := rfl
  have hn0_13 : isNormCNF [[14], [15], [17, 19], [18, 19]] = true := rfl
  have hr1_13 : restrictCNF [[13, 14], [13, 15], [14, 18], [15, 17], [17, 19], [18, 19]] 13 true = [[14, 18], [15, 17], [17, 19], [18, 19]] := rfl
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
  have hn1_19 : isNormCNF [[13, 14], [13, 15], [14, 18], [15, 17]] = true := rfl
  cnf_first_gate (vs := [13, 14, 15, 17, 18, 19]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_731 rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km2_d2 hn hn0_13 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_724) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_13 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_731 rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km2_d2 hn hn0_13 hr0_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km1_d2 hn hn0_15 hr1_13 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km1_d2 hn hn1_15 hr1_13 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_17 hr0_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_731 rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km2_d2 hn hn0_13 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km1_d2 hn hn0_17 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km1_d2 hn hn1_17 hr1_13 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_13 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_731 rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km2_d2 hn hn0_13 hr0_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_13 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km1_d2 hn hn1_18 hr1_13 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_19 hr0_13 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_731 rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km2_d2 hn hn0_13 hr0_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km1_d2 hn hn0_19 hr1_13 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720) (fg_km1_d2 hn hn1_19 hr1_13 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_720)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_15 hr0_14 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_737 rfl (le_of_ble rfl) s_Grid3x3_x4_0_724) (fg_km2_d2 hn hn0_14 hr0_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km1_d2 hn hn0_15 hr1_14 hr0_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_724) (fg_km1_d2 hn hn1_15 hr1_14 hr1_15 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_724)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_728 rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km2_d2 hn hn0_14 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_724) (fg_km2_d2 hn hn1_14 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_14 hr0_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_14 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_724) (fg_km2_d2 hn hn1_14 hr1_14 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_14 hr0_14 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_734 rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km2_d2 hn hn0_14 hr0_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km1_d2 hn hn0_19 hr1_14 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_724) (fg_km2_d2 hn hn1_14 hr1_14 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_17 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_728 rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km2_d2 hn hn0_15 hr0_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km1_d2 hn hn0_17 hr1_15 hr0_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn1_15 hr1_15 hr1_17 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_18 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_740 rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn0_15 hr0_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_15 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn1_15 hr1_15 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_15 hr0_15 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_734 rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km2_d2 hn hn0_15 hr0_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km1_d2 hn hn0_19 hr1_15 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_725) (fg_km2_d2 hn hn1_15 hr1_15 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_18 hr0_17 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_728 rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km2_d2 hn hn0_17 hr0_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km1_d2 hn hn0_18 hr1_17 hr0_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km1_d2 hn hn1_18 hr1_17 hr1_18 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_17 hr0_17 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_734 rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km2_d2 hn hn0_17 hr0_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km1_d2 hn hn0_19 hr1_17 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_722) (fg_km2_d2 hn hn1_17 hr1_17 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_18 hr0_18 hr0_19 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_734 rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km2_d2 hn hn0_18 hr0_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721) (fg_km1_d2 hn hn0_19 hr1_18 hr0_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_723) (fg_km2_d2 hn hn1_18 hr1_18 hr1_19 rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_721)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_Grid3x3_x4_0_742 : FcLB (evalCNF [[13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_741

theorem s_Grid3x3_x4_0_743 : FcLB (evalCNF [[8], [13, 14], [14, 18], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_742

theorem s_Grid3x3_x4_0_744 : FcLB (evalCNF [[8, 9], [9, 14], [14, 18], [17, 19], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_505

theorem s_Grid3x3_x4_0_745 : FcLB (evalCNF [[8, 9], [14, 18], [17, 19], [9, 13, 14], [16, 18, 19]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_744

theorem s_Grid3x3_x4_0_746 : FcLB (evalCNF [[15, 17], [16, 19], [17, 19], [13, 15, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Grid3x3_x4_0_747 : FcLB (evalCNF [[15, 17], [17, 19], [13, 15, 16]]) 5 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_339

theorem s_Grid3x3_x4_0_748 : FcLB (evalCNF [[15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 7 :=
  cnf_split2 (v := 18) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Grid3x3_x4_0_746 s_Grid3x3_x4_0_747

theorem s_Grid3x3_x4_0_749 : FcLB (evalCNF [[8], [15, 17], [17, 19], [13, 15, 16], [16, 18, 19]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Grid3x3_x4_0_748

end FcKernel.Certs
