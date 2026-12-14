import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Grid3x3_c0
import FcKernel.Certs.COVER_Grid3x3_c1

namespace FcKernel.Certs

theorem s_COVER_Grid3x3_500 : FcLB (evalCNF [[2, 3], [2, 4], [3, 5], [4, 9], [9, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_498 s_COVER_Grid3x3_499

theorem s_COVER_Grid3x3_501 : FcLB (evalCNF [[10], [2, 3], [2, 4], [3, 5], [4, 9], [9, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_500

theorem s_COVER_Grid3x3_502 : FcLB (evalCNF [[2, 3], [2, 4], [4, 9], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_427 s_COVER_Grid3x3_428

theorem s_COVER_Grid3x3_503 : FcLB (evalCNF [[2, 3], [2, 4], [3, 5], [4, 9], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_502

theorem s_COVER_Grid3x3_504 : FcLB (evalCNF [[2, 3], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_501 s_COVER_Grid3x3_503

theorem s_COVER_Grid3x3_505 : FcLB (evalCNF [[2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_504

theorem s_COVER_Grid3x3_506 : FcLB (evalCNF [[1], [2, 3], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_504

theorem s_COVER_Grid3x3_507 : FcLB (evalCNF [[2, 4], [4, 9], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_508 : FcLB (evalCNF [[10], [2, 4], [4, 9], [9, 11]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_507

theorem s_COVER_Grid3x3_509 : FcLB (evalCNF [[2, 4], [4, 9], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_510 : FcLB (evalCNF [[2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_508 s_COVER_Grid3x3_509

theorem s_COVER_Grid3x3_511 : FcLB (evalCNF [[1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_510

theorem s_COVER_Grid3x3_512 : FcLB (evalCNF [[1, 6], [6, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_513 : FcLB (evalCNF [[9], [1, 6], [6, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_512

theorem s_COVER_Grid3x3_514 : FcLB (evalCNF [[1, 6], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_515 : FcLB (evalCNF [[1, 6], [4, 9], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_513 s_COVER_Grid3x3_514

theorem s_COVER_Grid3x3_516 : FcLB (evalCNF [[1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_515

theorem s_COVER_Grid3x3_517 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_511 s_COVER_Grid3x3_516

theorem s_COVER_Grid3x3_518 : FcLB (evalCNF [[3], [0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_517

theorem s_COVER_Grid3x3_519 : FcLB (evalCNF [[9], [0, 1], [1, 5], [2, 4], [3, 5], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_92

theorem s_COVER_Grid3x3_520 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [3, 5], [4, 9], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_92

theorem s_COVER_Grid3x3_521 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3]]) 10 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_519 s_COVER_Grid3x3_520

theorem s_COVER_Grid3x3_522 : FcLB (evalCNF [[10], [0, 1], [1, 5], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_521

theorem s_COVER_Grid3x3_523 : FcLB (evalCNF [[4], [0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_230

theorem s_COVER_Grid3x3_524 : FcLB (evalCNF [[4], [11], [0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_523

theorem s_COVER_Grid3x3_525 : FcLB (evalCNF [[11], [0, 1], [0, 3], [3, 5], [6, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_179

theorem s_COVER_Grid3x3_526 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 10], [10, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_179

theorem s_COVER_Grid3x3_527 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_525 s_COVER_Grid3x3_526

theorem s_COVER_Grid3x3_528 : FcLB (evalCNF [[4], [0, 1], [0, 3], [3, 5], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527

theorem s_COVER_Grid3x3_529 : FcLB (evalCNF [[9], [10], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]]) 11 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_475

theorem s_COVER_Grid3x3_530 : FcLB (evalCNF [[5], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_510

theorem s_COVER_Grid3x3_531 : FcLB (evalCNF [[5, 6], [6, 10], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_532 : FcLB (evalCNF [[9], [5, 6], [6, 10], [10, 11]]) 5 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_531

theorem s_COVER_Grid3x3_533 : FcLB (evalCNF [[5, 6], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_534 : FcLB (evalCNF [[4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_532 s_COVER_Grid3x3_533

theorem s_COVER_Grid3x3_535 : FcLB (evalCNF [[2, 4], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 8 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_534

theorem s_COVER_Grid3x3_536 : FcLB (evalCNF [[2, 4], [3, 5], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 10 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_530 s_COVER_Grid3x3_535

theorem s_COVER_Grid3x3_537 : FcLB (evalCNF [[0], [2, 4], [3, 5], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_536

set_option maxHeartbeats 4000000 in
theorem s_COVER_Grid3x3_538 : FcLB (evalCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 0 false = [[1], [2, 3], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 3], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 0 true = [[2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]] := rfl
  have hn1_0 : isNormCNF [[2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 1 false = [[0], [2, 4], [3, 5], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 4], [3, 5], [4, 9], [5, 6], [6, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 1 true = [[2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 2 false = [[4], [0, 1], [0, 3], [3, 5], [6, 10], [9, 11], [10, 11], [1, 5, 6]] := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 2 true = [[0, 1], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]] := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 3 false = [[5], [0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] := rfl
  have hn0_3 : isNormCNF [[5], [0, 1], [0, 2], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 3 true = [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11], [1, 5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 4 false = [[2], [9], [0, 1], [3, 5], [6, 10], [10, 11], [1, 5, 6]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [0, 1], [3, 5], [6, 10], [10, 11], [1, 5, 6]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 4 true = [[0, 1], [3, 5], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [3, 5], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 5 false = [[3], [0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] := rfl
  have hn0_5 : isNormCNF [[3], [0, 1], [1, 6], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 5 true = [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 6 false = [[10], [0, 1], [1, 5], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [1, 5], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 6 true = [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [10, 11], [0, 2, 3]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [10, 11], [0, 2, 3]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 9 false = [[4], [11], [0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [0, 1], [3, 5], [6, 10], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 9 true = [[0, 1], [2, 4], [3, 5], [6, 10], [10, 11], [0, 2, 3], [1, 5, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [2, 4], [3, 5], [6, 10], [10, 11], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 10 false = [[6], [11], [0, 1], [2, 4], [3, 5], [4, 9], [0, 2, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [11], [0, 1], [2, 4], [3, 5], [4, 9], [0, 2, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 10 true = [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 4], [3, 5], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 11 false = [[9], [10], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]] := rfl
  have hn0_11 : isNormCNF [[9], [10], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] 11 true = [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [0, 2, 3], [1, 5, 6]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [0, 2, 3], [1, 5, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_506) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_506) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_491) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_491)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_496) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_492) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_496) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_506) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_491) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn0_0 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn1_0 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_506) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_491) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km2_d2 hn hn1_1 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_496) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_492) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_496) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_492)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_537) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn0_1 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn1_1 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_537) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_505) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_1 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn1_11 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_528) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_458)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_496) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_492) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn0_3 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn1_3 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_496) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_492) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn0_4 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km2_d2 hn hn1_4 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_454)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_4 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_518) (fg_km1_d2 hn hn0_10 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482) (fg_km1_d2 hn hn1_10 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_482)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_5 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_522) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_481)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_524) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_495) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_477)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_529) (fg_km2_d2 hn hn1_10 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_232)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_539 : FcLB (evalCNF [[0, 1], [2, 4], [0, 2, 3], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_473

theorem s_COVER_Grid3x3_540 : FcLB (evalCNF [[0, 1], [2, 4], [8, 10], [0, 2, 3], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_539

theorem s_COVER_Grid3x3_541 : FcLB (evalCNF [[0, 1], [2, 4], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_108

theorem s_COVER_Grid3x3_542 : FcLB (evalCNF [[4], [0, 1], [0, 3], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_174

theorem s_COVER_Grid3x3_543 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_544 : FcLB (evalCNF [[6], [0, 1], [0, 2], [2, 4]]) 5 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_543

theorem s_COVER_Grid3x3_545 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_546 : FcLB (evalCNF [[0, 1], [0, 2], [1, 6], [2, 4], [6, 10]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_544 s_COVER_Grid3x3_545

theorem s_COVER_Grid3x3_547 : FcLB (evalCNF [[0, 1], [0, 2], [2, 4], [6, 10], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_546

theorem s_COVER_Grid3x3_548 : FcLB (evalCNF [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6]]) 9 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_547

theorem s_COVER_Grid3x3_549 : FcLB (evalCNF [[5, 6], [6, 10], [8, 10], [3, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_550 : FcLB (evalCNF [[6, 10], [8, 10], [3, 5, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_69

theorem s_COVER_Grid3x3_551 : FcLB (evalCNF [[6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_549 s_COVER_Grid3x3_550

theorem s_COVER_Grid3x3_552 : FcLB (evalCNF [[4], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_551

theorem s_COVER_Grid3x3_553 : FcLB (evalCNF [[2, 4], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_552

theorem s_COVER_Grid3x3_554 : FcLB (evalCNF [[3, 8], [6, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_555 : FcLB (evalCNF [[2], [3, 8], [6, 10], [8, 10]]) 5 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_554

theorem s_COVER_Grid3x3_556 : FcLB (evalCNF [[2, 3], [3, 8], [6, 10], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_557 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [6, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_555 s_COVER_Grid3x3_556

theorem s_COVER_Grid3x3_558 : FcLB (evalCNF [[2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]]) 8 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_557

theorem s_COVER_Grid3x3_559 : FcLB (evalCNF [[2, 4], [6, 10], [8, 10], [0, 2, 3], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_558

theorem s_COVER_Grid3x3_560 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [3, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_561 : FcLB (evalCNF [[0, 1], [1, 5], [3, 5, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_459

theorem s_COVER_Grid3x3_562 : FcLB (evalCNF [[0, 1], [1, 5], [0, 2, 3], [3, 5, 8]]) 7 :=
  cnf_split2 (v := 2) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_560 s_COVER_Grid3x3_561

theorem s_COVER_Grid3x3_563 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [0, 2, 3], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_562

theorem s_COVER_Grid3x3_564 : FcLB (evalCNF [[10], [0, 1], [1, 5], [2, 4], [0, 2, 3], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_563

theorem s_COVER_Grid3x3_565 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_566 : FcLB (evalCNF [[10], [2, 3], [2, 4], [3, 8]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_565

theorem s_COVER_Grid3x3_567 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [8, 10]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_568 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [6, 10], [8, 10]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_566 s_COVER_Grid3x3_567

theorem s_COVER_Grid3x3_569 : FcLB (evalCNF [[2, 3], [2, 4], [6, 10], [8, 10], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_568

theorem s_COVER_Grid3x3_570 : FcLB (evalCNF [[1], [2, 3], [2, 4], [6, 10], [8, 10], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_569

theorem s_COVER_Grid3x3_571 : FcLB (evalCNF [[1, 6], [6, 10]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_572 : FcLB (evalCNF [[8], [1, 6], [6, 10]]) 3 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_571

theorem s_COVER_Grid3x3_573 : FcLB (evalCNF [[0], [8], [1, 6], [6, 10]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_572

theorem s_COVER_Grid3x3_574 : FcLB (evalCNF [[0, 1], [1, 6]]) 2 :=
  cnf_ess rfl (le_of_ble rfl)

theorem s_COVER_Grid3x3_575 : FcLB (evalCNF [[3], [0, 1], [1, 6]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_574

theorem s_COVER_Grid3x3_576 : FcLB (evalCNF [[3], [10], [0, 1], [1, 6]]) 4 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_575

theorem s_COVER_Grid3x3_577 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 false = [[1], [3], [6, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 true = [[1, 6], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 false = [[0], [6], [3, 8], [8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 8], [8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 true = [[0, 3], [3, 8], [6, 10], [8, 10]] := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 false = [[0], [8], [1, 6], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [8], [1, 6], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 true = [[0, 1], [1, 6], [6, 10], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 10], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 false = [[1], [10], [0, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [10], [0, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 true = [[0, 1], [0, 3], [3, 8], [8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [3, 8], [8, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 false = [[3], [10], [0, 1], [1, 6]] := rfl
  have hn0_8 : isNormCNF [[3], [10], [0, 1], [1, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 true = [[0, 1], [0, 3], [1, 6], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 false = [[6], [8], [0, 1], [0, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [0, 1], [0, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 true = [[0, 1], [0, 3], [1, 6], [3, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_251 rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_236) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn1_6 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_251 rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_238) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_578 : FcLB (evalCNF [[0, 1], [1, 6], [3, 8], [6, 10], [8, 10], [0, 2, 3]]) 9 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_577

theorem s_COVER_Grid3x3_579 : FcLB (evalCNF [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]]) 10 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_578

theorem s_COVER_Grid3x3_580 : FcLB (evalCNF [[0, 1], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_551

theorem s_COVER_Grid3x3_581 : FcLB (evalCNF [[2], [0, 1], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_580

set_option maxHeartbeats 4000000 in
theorem s_COVER_Grid3x3_582 : FcLB (evalCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 12 :=
  have hn : isNormCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 0 false = [[1], [2, 3], [2, 4], [6, 10], [8, 10], [3, 5, 8]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 3], [2, 4], [6, 10], [8, 10], [3, 5, 8]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 0 true = [[2, 4], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_0 : isNormCNF [[2, 4], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 1 false = [[0], [2, 4], [5, 6], [6, 10], [8, 10], [3, 5, 8]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 4], [5, 6], [6, 10], [8, 10], [3, 5, 8]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 1 true = [[2, 4], [6, 10], [8, 10], [0, 2, 3], [3, 5, 8]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [6, 10], [8, 10], [0, 2, 3], [3, 5, 8]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 2 false = [[4], [0, 1], [0, 3], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 2 true = [[0, 1], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 3 false = [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [8, 10], [1, 5, 6]] := rfl
  have hn0_3 : isNormCNF [[0, 1], [0, 2], [2, 4], [5, 8], [6, 10], [8, 10], [1, 5, 6]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 3 true = [[0, 1], [2, 4], [6, 10], [8, 10], [1, 5, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [2, 4], [6, 10], [8, 10], [1, 5, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 4 false = [[2], [0, 1], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hn0_4 : isNormCNF [[2], [0, 1], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 4 true = [[0, 1], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 5 false = [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [1, 6], [2, 4], [3, 8], [6, 10], [8, 10], [0, 2, 3]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 5 true = [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 6 false = [[10], [0, 1], [1, 5], [2, 4], [0, 2, 3], [3, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [1, 5], [2, 4], [0, 2, 3], [3, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 6 true = [[0, 1], [2, 4], [8, 10], [0, 2, 3], [3, 5, 8]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 4], [8, 10], [0, 2, 3], [3, 5, 8]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 8 false = [[10], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[10], [0, 1], [2, 4], [3, 5], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 8 true = [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 10 false = [[6], [8], [0, 1], [2, 4], [0, 2, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [0, 1], [2, 4], [0, 2, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] 10 true = [[0, 1], [2, 4], [0, 2, 3], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 4], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_570) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_570) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_553) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_570) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_570) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175) (fg_km2_d2 hn hn1_0 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_570) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_553)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540) (fg_km2_d2 hn hn1_0 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_570) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_553) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km4 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d2 hn hn1_1 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km4 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175) (fg_km2_d2 hn hn1_1 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_559)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540) (fg_km2_d2 hn hn1_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548)) (forall_mem_cons (forall_bool2 (fg_km4 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_559) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km3 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km3 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d1 hn hr1_4 rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km3 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d2 hn hn1_2 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn1_2 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn1_2 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km3 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_542) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km2_d2 hn hn1_3 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km2_d2 hn hn1_3 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km3 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_435) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_581) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175) (fg_km1_d2 hn hn1_10 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_175)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn0_5 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn0_5 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km2_d2 hn hn1_5 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548)) (forall_mem_cons (forall_bool2 (fg_km1_d1 hn hr0_5 rfl (le_of_ble rfl) s_COVER_Grid3x3_579) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541) (fg_km4 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_541)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_564) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_540)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_493) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_548)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_583 : FcLB (evalCNF [[9], [0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 13 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_582

theorem s_COVER_Grid3x3_584 : FcLB (evalCNF [[6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_358

theorem s_COVER_Grid3x3_585 : FcLB (evalCNF [[0, 3], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_584

theorem s_COVER_Grid3x3_586 : FcLB (evalCNF [[6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_211

theorem s_COVER_Grid3x3_587 : FcLB (evalCNF [[9], [0, 1], [0, 3], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_256

theorem s_COVER_Grid3x3_588 : FcLB (evalCNF [[6, 10], [9, 11], [10, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_589 : FcLB (evalCNF [[1], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_588

theorem s_COVER_Grid3x3_590 : FcLB (evalCNF [[1, 6], [6, 10], [9, 11], [10, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_591 : FcLB (evalCNF [[0, 1], [1, 6], [6, 10], [9, 11], [10, 11]]) 7 :=
  cnf_split2 (v := 0) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_589 s_COVER_Grid3x3_590

theorem s_COVER_Grid3x3_592 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [10, 11], [1, 5, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_591

theorem s_COVER_Grid3x3_593 : FcLB (evalCNF [[0, 1], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_592

theorem s_COVER_Grid3x3_594 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5], [3, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_595 : FcLB (evalCNF [[0, 1], [0, 3], [3, 5, 8]]) 5 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_217

theorem s_COVER_Grid3x3_596 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5, 6], [3, 5, 8]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_594 s_COVER_Grid3x3_595

theorem s_COVER_Grid3x3_597 : FcLB (evalCNF [[9], [0, 1], [0, 3], [1, 5, 6], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_596

theorem s_COVER_Grid3x3_598 : FcLB (evalCNF [[0, 1], [0, 3], [9, 11], [1, 5, 6], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_597

theorem s_COVER_Grid3x3_599 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_600 : FcLB (evalCNF [[11], [0, 1], [0, 3], [3, 8]]) 5 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_599

theorem s_COVER_Grid3x3_601 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8], [8, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_602 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8], [8, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_600 s_COVER_Grid3x3_601

theorem s_COVER_Grid3x3_603 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8], [9, 11], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_602

theorem s_COVER_Grid3x3_604 : FcLB (evalCNF [[0, 1], [0, 3], [9, 11], [3, 5, 8], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_603

theorem s_COVER_Grid3x3_605 : FcLB (evalCNF [[5, 6], [6, 10], [8, 10], [3, 5, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_606 : FcLB (evalCNF [[5, 6], [6, 10], [3, 5, 8]]) 5 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_344

theorem s_COVER_Grid3x3_607 : FcLB (evalCNF [[5, 6], [6, 10], [3, 5, 8], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_605 s_COVER_Grid3x3_606

theorem s_COVER_Grid3x3_608 : FcLB (evalCNF [[5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_607

theorem s_COVER_Grid3x3_609 : FcLB (evalCNF [[0], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_608

theorem s_COVER_Grid3x3_610 : FcLB (evalCNF [[3, 8], [8, 11], [9, 11]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_611 : FcLB (evalCNF [[0], [3, 8], [8, 11], [9, 11]]) 5 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_610

theorem s_COVER_Grid3x3_612 : FcLB (evalCNF [[0, 3], [3, 8], [8, 11], [9, 11]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_613 : FcLB (evalCNF [[0, 1], [0, 3], [3, 8], [8, 11], [9, 11]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_611 s_COVER_Grid3x3_612

theorem s_COVER_Grid3x3_614 : FcLB (evalCNF [[0, 1], [0, 3], [8, 11], [9, 11], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_613

theorem s_COVER_Grid3x3_615 : FcLB (evalCNF [[6], [0, 1], [0, 3], [8, 11], [9, 11], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_614

theorem s_COVER_Grid3x3_616 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]]) 8 :=
  have hn : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 false = [[1], [3], [6, 10], [8, 10]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 10], [8, 10]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 0 true = [[1, 6], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_0 : isNormCNF [[1, 6], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 false = [[0], [6], [3, 8], [8, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [6], [3, 8], [8, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 1 true = [[0, 3], [3, 8], [6, 10], [8, 10]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [3, 8], [6, 10], [8, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 false = [[0], [8], [1, 6], [6, 10]] := rfl
  have hn0_3 : isNormCNF [[0], [8], [1, 6], [6, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 3 true = [[0, 1], [1, 6], [6, 10], [8, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [1, 6], [6, 10], [8, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 false = [[1], [10], [0, 3], [3, 8]] := rfl
  have hn0_6 : isNormCNF [[1], [10], [0, 3], [3, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 6 true = [[0, 1], [0, 3], [3, 8], [8, 10]] := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 false = [[3], [10], [0, 1], [1, 6]] := rfl
  have hn0_8 : isNormCNF [[3], [10], [0, 1], [1, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 8 true = [[0, 1], [0, 3], [1, 6], [6, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [1, 6], [6, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 false = [[6], [8], [0, 1], [0, 3]] := rfl
  have hn0_10 : isNormCNF [[6], [8], [0, 1], [0, 3]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10]] 10 true = [[0, 1], [0, 3], [1, 6], [3, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 6, 8, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_1 hr0_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_169 rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_0 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn1_0 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_0 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_169 rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_156)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_3 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_1 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn1_1 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn1_1 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_1 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn1_1 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_172 rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_155)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_3 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_3 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_573 rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km2_d2 hn hn0_3 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_239)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_6 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_254 rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_237)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_10 hr0_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_576 rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_154) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_157)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_617 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [8, 10, 11]]) 9 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_616

theorem s_COVER_Grid3x3_618 : FcLB (evalCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_617

theorem s_COVER_Grid3x3_619 : FcLB (evalCNF [[0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_596

theorem s_COVER_Grid3x3_620 : FcLB (evalCNF [[11], [0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_619

set_option maxHeartbeats 4000000 in
theorem s_COVER_Grid3x3_621 : FcLB (evalCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 12 :=
  have hn : isNormCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 0 false = [[1], [3], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [3], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 0 true = [[6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 1 false = [[0], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 1 true = [[0, 3], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[0, 3], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 3 false = [[0], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn0_3 : isNormCNF [[0], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 3 true = [[0, 1], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 5 false = [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 3], [1, 6], [3, 8], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 5 true = [[0, 1], [0, 3], [6, 10], [9, 11], [8, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [0, 3], [6, 10], [9, 11], [8, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 6 false = [[10], [0, 1], [0, 3], [1, 5], [9, 11], [3, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [0, 3], [1, 5], [9, 11], [3, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 6 true = [[0, 1], [0, 3], [9, 11], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [0, 3], [9, 11], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 8 false = [[0, 1], [0, 3], [3, 5], [6, 10], [9, 11], [10, 11], [1, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [0, 3], [3, 5], [6, 10], [9, 11], [10, 11], [1, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 8 true = [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 9 false = [[11], [0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hn0_9 : isNormCNF [[11], [0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 9 true = [[0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 10 false = [[6], [0, 1], [0, 3], [8, 11], [9, 11], [3, 5, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [0, 3], [8, 11], [9, 11], [3, 5, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 10 true = [[0, 1], [0, 3], [9, 11], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [0, 3], [9, 11], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 11 false = [[9], [0, 1], [0, 3], [6, 10], [8, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hr1_11 : restrictCNF [[0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 11 true = [[0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [0, 3], [6, 10], [1, 5, 6], [3, 5, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 3, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585) (fg_km2_d2 hn hn1_0 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km2_d2 hn hn0_0 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km2_d2 hn hn1_0 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593)) (forall_mem_cons (forall_bool2 (fg_km2_d1 hn hr0_5 rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km3 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_604) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257) (fg_km2_d2 hn hn1_0 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_615) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_598) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km4 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_586)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257) (fg_km2_d2 hn hn1_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn1_1 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_609) (fg_km2_d2 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_585)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257) (fg_km2_d2 hn hn1_3 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_3 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_370) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_593)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km4 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn0_5 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_615) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_5 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_618) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km4 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_604)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn1_6 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_615) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_598) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_615) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km4 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_604)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_615) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_598)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_527) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km4 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_620) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d1 hn hr1_9 rfl (le_of_ble rfl) s_COVER_Grid3x3_257)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_615) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_587) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_598)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_622 : FcLB (evalCNF [[4], [0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 13 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_621

theorem s_COVER_Grid3x3_623 : FcLB (evalCNF [[2], [0, 1], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_258

theorem s_COVER_Grid3x3_624 : FcLB (evalCNF [[2], [9], [0, 1], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_623

theorem s_COVER_Grid3x3_625 : FcLB (evalCNF [[0, 1], [0, 3], [1, 5]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_626 : FcLB (evalCNF [[0, 1], [1, 5], [0, 2, 3]]) 5 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_625

theorem s_COVER_Grid3x3_627 : FcLB (evalCNF [[0, 1], [1, 5], [0, 2, 3], [3, 5, 8]]) 7 :=
  cnf_split2 (v := 8) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_91 s_COVER_Grid3x3_626

theorem s_COVER_Grid3x3_628 : FcLB (evalCNF [[4], [0, 1], [1, 5], [0, 2, 3], [3, 5, 8]]) 8 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_627

theorem s_COVER_Grid3x3_629 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [4, 9], [0, 2, 3], [3, 5, 8]]) 10 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_628 s_COVER_Grid3x3_563

theorem s_COVER_Grid3x3_630 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_629

theorem s_COVER_Grid3x3_631 : FcLB (evalCNF [[10], [0, 1], [1, 5], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_630

theorem s_COVER_Grid3x3_632 : FcLB (evalCNF [[0, 1], [1, 5], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8]]) 11 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_629

theorem s_COVER_Grid3x3_633 : FcLB (evalCNF [[10], [0, 1], [1, 5], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_632

theorem s_COVER_Grid3x3_634 : FcLB (evalCNF [[4], [0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 11 :=
  cnf_pin1 (v := 4) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_195

theorem s_COVER_Grid3x3_635 : FcLB (evalCNF [[4], [11], [0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_634

theorem s_COVER_Grid3x3_636 : FcLB (evalCNF [[5, 6], [6, 10], [8, 10]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Grid3x3_637 : FcLB (evalCNF [[5, 6], [6, 10], [8, 10, 11]]) 5 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_636

theorem s_COVER_Grid3x3_638 : FcLB (evalCNF [[5, 6], [6, 10], [3, 5, 8], [8, 10, 11]]) 7 :=
  cnf_split2 (v := 3) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_200 s_COVER_Grid3x3_637

theorem s_COVER_Grid3x3_639 : FcLB (evalCNF [[9], [5, 6], [6, 10], [3, 5, 8], [8, 10, 11]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_638

theorem s_COVER_Grid3x3_640 : FcLB (evalCNF [[4, 9], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 10 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Grid3x3_639 s_COVER_Grid3x3_608

theorem s_COVER_Grid3x3_641 : FcLB (evalCNF [[2, 4], [4, 9], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_640

theorem s_COVER_Grid3x3_642 : FcLB (evalCNF [[0], [2, 4], [4, 9], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]]) 12 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_641

theorem s_COVER_Grid3x3_643 : FcLB (evalCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]]) 8 :=
  have hn : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 false = [[3], [4], [8, 11], [9, 11]] := rfl
  have hn0_2 : isNormCNF [[3], [4], [8, 11], [9, 11]] = true := rfl
  have hr1_2 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 2 true = [[3, 8], [4, 9], [8, 11], [9, 11]] := rfl
  have hr0_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 false = [[2], [8], [4, 9], [9, 11]] := rfl
  have hn0_3 : isNormCNF [[2], [8], [4, 9], [9, 11]] = true := rfl
  have hr1_3 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 3 true = [[2, 4], [4, 9], [8, 11], [9, 11]] := rfl
  have hn1_3 : isNormCNF [[2, 4], [4, 9], [8, 11], [9, 11]] = true := rfl
  have hr0_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 false = [[2], [9], [3, 8], [8, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [3, 8], [8, 11]] = true := rfl
  have hr1_4 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 4 true = [[2, 3], [3, 8], [8, 11], [9, 11]] := rfl
  have hn1_4 : isNormCNF [[2, 3], [3, 8], [8, 11], [9, 11]] = true := rfl
  have hr0_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 false = [[3], [11], [2, 4], [4, 9]] := rfl
  have hn0_8 : isNormCNF [[3], [11], [2, 4], [4, 9]] = true := rfl
  have hr1_8 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 8 true = [[2, 3], [2, 4], [4, 9], [9, 11]] := rfl
  have hn1_8 : isNormCNF [[2, 3], [2, 4], [4, 9], [9, 11]] = true := rfl
  have hr0_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 false = [[4], [11], [2, 3], [3, 8]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [2, 3], [3, 8]] = true := rfl
  have hr1_9 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 9 true = [[2, 3], [2, 4], [3, 8], [8, 11]] := rfl
  have hn1_9 : isNormCNF [[2, 3], [2, 4], [3, 8], [8, 11]] = true := rfl
  have hr0_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 false = [[8], [9], [2, 3], [2, 4]] := rfl
  have hn0_11 : isNormCNF [[8], [9], [2, 3], [2, 4]] = true := rfl
  have hr1_11 : restrictCNF [[2, 3], [2, 4], [3, 8], [4, 9], [8, 11], [9, 11]] 11 true = [[2, 3], [2, 4], [3, 8], [4, 9]] := rfl
  have hn1_11 : isNormCNF [[2, 3], [2, 4], [3, 8], [4, 9]] = true := rfl
  cnf_first_gate (vs := [2, 3, 4, 8, 9, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_3 hr0_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_4 hr0_2 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_8 hr0_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_2 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_11 hr0_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_121 rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115) (fg_km1_d2 hn hn1_11 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_115)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_127 rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn0_3 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_3 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn1_3 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_14 rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn0_3 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_3 hr0_3 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_3 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_0) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_8 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_4 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn1_4 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_14 rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn1_4 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_114) (fg_km2_d2 hn hn1_4 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_124 rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_8 hr0_8 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_113) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_11 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_130 rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_1) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_117)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_644 : FcLB (evalCNF [[2, 3], [2, 4], [4, 9], [8, 11], [9, 11], [3, 5, 8]]) 9 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_643

theorem s_COVER_Grid3x3_645 : FcLB (evalCNF [[2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 10 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_644

theorem s_COVER_Grid3x3_646 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_645

theorem s_COVER_Grid3x3_647 : FcLB (evalCNF [[6], [0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_646

theorem s_COVER_Grid3x3_648 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_645

theorem s_COVER_Grid3x3_649 : FcLB (evalCNF [[6], [0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_648

theorem s_COVER_Grid3x3_650 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_645

theorem s_COVER_Grid3x3_651 : FcLB (evalCNF [[6], [0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_650

theorem s_COVER_Grid3x3_652 : FcLB (evalCNF [[6], [0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_648

set_option maxHeartbeats 4000000 in
theorem s_COVER_Grid3x3_653 : FcLB (evalCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]]) 16 :=
  have hn : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 0 false = [[1], [2, 3], [2, 4], [4, 9], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] := rfl
  have hn0_0 : isNormCNF [[1], [2, 3], [2, 4], [4, 9], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 0 true = [[2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_0 : isNormCNF [[2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 1 false = [[0], [2, 4], [4, 9], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 4], [4, 9], [5, 6], [6, 10], [9, 11], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 1 true = [[2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_1 : isNormCNF [[2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 2 false = [[4], [0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn0_2 : isNormCNF [[4], [0, 1], [0, 3], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 2 true = [[0, 1], [4, 9], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [4, 9], [6, 10], [9, 11], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 3 false = [[0, 1], [0, 2], [2, 4], [4, 9], [5, 8], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 3 true = [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [1, 5, 6], [8, 10, 11]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 4 false = [[2], [9], [0, 1], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn0_4 : isNormCNF [[2], [9], [0, 1], [6, 10], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 4 true = [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 5 false = [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [1, 6], [2, 4], [3, 8], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 5 true = [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [8, 10, 11]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 6 false = [[10], [0, 1], [1, 5], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8]] := rfl
  have hn0_6 : isNormCNF [[10], [0, 1], [1, 5], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 6 true = [[0, 1], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 4], [4, 9], [9, 11], [0, 2, 3], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 8 false = [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [2, 4], [3, 5], [4, 9], [6, 10], [9, 11], [10, 11], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 8 true = [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 9 false = [[4], [11], [0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] := rfl
  have hn0_9 : isNormCNF [[4], [11], [0, 1], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 9 true = [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [2, 4], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 10 false = [[6], [0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]] := rfl
  have hn0_10 : isNormCNF [[6], [0, 1], [2, 4], [4, 9], [8, 11], [9, 11], [0, 2, 3], [3, 5, 8]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 10 true = [[0, 1], [2, 4], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 4], [4, 9], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr0_11 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 11 false = [[9], [0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] := rfl
  have hn0_11 : isNormCNF [[9], [0, 1], [2, 4], [6, 10], [8, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  have hr1_11 : restrictCNF [[0, 1], [2, 4], [4, 9], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [3, 5, 8], [8, 10, 11]] 11 true = [[0, 1], [2, 4], [4, 9], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] := rfl
  have hn1_11 : isNormCNF [[0, 1], [2, 4], [4, 9], [6, 10], [0, 2, 3], [1, 5, 6], [3, 5, 8]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_1 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_642 rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km2_d2 hn hn0_0 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn0_0 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88) (fg_km2_d2 hn hn1_0 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn1_0 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km4 hn hn0_0 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_0 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_624 rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km2_d2 hn hn0_0 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km4 hn hn0_0 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_0 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_6 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_633 rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km2_d2 hn hn0_0 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km4 hn hn0_0 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn1_0 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_9 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_635 rfl (le_of_ble rfl) s_COVER_Grid3x3_197) (fg_km2_d2 hn hn0_0 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_0 hr0_0 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_647 rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km2_d2 hn hn0_0 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_215) (fg_km2_d2 hn hn1_0 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_0 hr0_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_0 hr0_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km2_d2 hn hn1_0 hr1_0 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_0 hr1_0 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn0_1 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km4 hn hn0_1 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_1 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_4 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_624 rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km2_d2 hn hn0_1 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km2_d2 hn hn1_1 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_262)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km4 hn hn0_1 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_1 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_1 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_642 rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km4 hn hn0_1 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn1_1 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_1 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_642 rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km2_d2 hn hn0_1 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_1 hr0_1 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_652 rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km2_d2 hn hn0_1 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km2_d2 hn hn1_1 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_1 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_1 hr0_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45) (fg_km1_d2 hn hn1_11 hr1_1 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_45)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn0_2 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88) (fg_km2_d2 hn hn1_2 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn1_2 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_622) (fg_km2_d2 hn hn0_2 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_88) (fg_km2_d2 hn hn1_2 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_2 hr0_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_2 hr0_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km2_d2 hn hn1_2 hr1_2 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_2 hr1_2 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km3 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km3 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km3 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km3 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km3 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km3 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km1_d2 hn hn1_11 hr0_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_451) (fg_km2_d2 hn hn1_3 hr1_3 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_3 hr1_3 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km4 hn hn0_4 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_6 hr0_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_624 rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km2_d2 hn hn0_4 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_260)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km4 hn hn0_4 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_261)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_624 rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km2_d2 hn hn0_4 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_4 hr0_4 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_649 rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km2_d2 hn hn0_4 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn0_10 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km2_d2 hn hn1_4 hr1_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_4 hr0_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_4 hr0_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km1_d2 hn hn0_11 hr1_4 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_265) (fg_km1_d2 hn hn1_11 hr1_4 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_264)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km3 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_5 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km3 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_5 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_263)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn0_5 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km3 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_5 hr1_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km1_d2 hn hn1_11 hr0_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_343) (fg_km2_d2 hn hn1_5 hr1_5 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_5 hr1_5 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km4 hn hn0_6 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_9 hr0_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_631 rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km2_d2 hn hn0_6 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151)) (forall_mem_cons (forall_bool2 (fg_km6 hn hn0_6 hr0_6 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_651 rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km2_d2 hn hn0_6 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_151) (fg_km2_d2 hn hn1_6 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_6 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_6 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km2_d2 hn hn1_6 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_6 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km3 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn1_8 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km3 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn1_8 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km1_d2 hn hn1_11 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_538) (fg_km2_d2 hn hn1_8 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_8 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km6 hn hn0_9 hr0_9 hr0_10 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_649 rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_197) (fg_km2_d2 hn hn1_9 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km2_d2 hn hn1_9 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn1_9 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_10 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_583) (fg_km2_d2 hn hn0_10 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_233) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_112)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Grid3x3_654 : FcLB (evalCNF [[0, 1], [2, 4], [6, 10], [9, 11], [0, 2, 3], [1, 5, 6], [4, 7, 9], [8, 10, 11], [3, 5, 7, 8]]) 17 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Grid3x3_653

end FcKernel.Certs
