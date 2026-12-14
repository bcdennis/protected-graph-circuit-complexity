import FcKernel.CertHelpers
import FcKernel.Certs.Q3_skew_p_c0
import FcKernel.Certs.Q3_skew_p_c1

namespace FcKernel.Certs

theorem s_Q3_skew_p_500 : FcLB (evalCNF [[1, 10], [8, 12], [13, 17], [10, 12, 13]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_179 s_Q3_skew_p_496 s_Q3_skew_p_187 s_Q3_skew_p_499 s_Q3_skew_p_189

theorem s_Q3_skew_p_501 : FcLB (evalCNF [[9], [1, 10], [8, 12], [13, 17], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_500

theorem s_Q3_skew_p_502 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [13, 17], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_500

theorem s_Q3_skew_p_503 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 15], [13, 17], [10, 12, 13]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_501 s_Q3_skew_p_502

theorem s_Q3_skew_p_504 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 15], [13, 17], [6, 15, 17], [10, 12, 13]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_495 s_Q3_skew_p_503

theorem s_Q3_skew_p_505 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 15], [6, 15, 17], [10, 12, 13], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_504

theorem s_Q3_skew_p_506 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [6, 15, 17], [9, 14, 15], [10, 12, 13], [13, 16, 17]]) 14 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_505

theorem s_Q3_skew_p_507 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [5, 14, 16], [6, 15, 17], [9, 14, 15], [10, 12, 13], [13, 16, 17]]) 16 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_494 s_Q3_skew_p_506

theorem s_Q3_skew_p_508 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [5, 14, 16], [6, 15, 17], [9, 14, 15], [10, 12, 13], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_507

theorem s_Q3_skew_p_509 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [11, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_200

theorem s_Q3_skew_p_510 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [13, 17], [6, 15, 17], [9, 14, 15], [10, 12, 13]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_504

theorem s_Q3_skew_p_511 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [6, 15, 17], [7, 13, 17], [9, 14, 15], [10, 12, 13]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_510

theorem s_Q3_skew_p_512 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [6, 15, 17], [9, 14, 15], [10, 12, 13], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_511

theorem s_Q3_skew_p_513 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_512

theorem s_Q3_skew_p_514 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [11, 16], [6, 15, 17], [10, 12, 13], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_142

theorem s_Q3_skew_p_515 : FcLB (evalCNF [[11], [8, 9], [8, 12], [9, 15], [12, 13], [13, 17], [15, 17]]) 9 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_66

theorem s_Q3_skew_p_516 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [13, 17], [15, 17], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_515

theorem s_Q3_skew_p_517 : FcLB (evalCNF [[9], [8, 12], [10, 11], [13, 17], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_190

theorem s_Q3_skew_p_518 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [13, 17], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_190

theorem s_Q3_skew_p_519 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [13, 17], [10, 12, 13]]) 10 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_517 s_Q3_skew_p_518

theorem s_Q3_skew_p_520 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [13, 17], [6, 15, 17], [10, 12, 13]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_516 s_Q3_skew_p_519

theorem s_Q3_skew_p_521 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [6, 15, 17], [10, 12, 13], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_520

theorem s_Q3_skew_p_522 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [5, 11, 16], [6, 15, 17], [10, 12, 13], [13, 16, 17]]) 15 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_514 s_Q3_skew_p_521

theorem s_Q3_skew_p_523 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [10, 11], [5, 11, 16], [6, 15, 17], [10, 12, 13], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_522

theorem s_Q3_skew_p_524 : FcLB (evalCNF [[8, 9], [8, 12], [9, 15], [1, 10, 11], [5, 11, 16], [6, 15, 17], [10, 12, 13], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_523

theorem s_Q3_skew_p_525 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [11, 14], [13, 17], [6, 15, 17], [9, 14, 15], [10, 12, 13]]) 13 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_193

theorem s_Q3_skew_p_526 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [13, 17], [6, 15, 17], [9, 14, 15], [10, 12, 13]]) 13 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_520

theorem s_Q3_skew_p_527 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [13, 17], [5, 11, 14], [6, 15, 17], [9, 14, 15], [10, 12, 13]]) 15 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_525 s_Q3_skew_p_526

theorem s_Q3_skew_p_528 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [5, 11, 14], [6, 15, 17], [7, 13, 17], [9, 14, 15], [10, 12, 13]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_527

theorem s_Q3_skew_p_529 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [5, 11, 14], [6, 15, 17], [7, 13, 17], [9, 14, 15], [10, 12, 13]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_528

theorem s_Q3_skew_p_530 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [15, 17], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_199

theorem s_Q3_skew_p_531 : FcLB (evalCNF [[8, 9], [8, 12], [15, 17], [1, 10, 11], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_530

theorem s_Q3_skew_p_532 : FcLB (evalCNF [[10, 11], [10, 13], [13, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_533 : FcLB (evalCNF [[14], [10, 11], [10, 13], [13, 16]]) 5 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_532

theorem s_Q3_skew_p_534 : FcLB (evalCNF [[10, 11], [10, 13], [13, 16], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_535 : FcLB (evalCNF [[9, 14], [10, 11], [10, 13], [13, 16], [11, 14, 16]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_533 s_Q3_skew_p_534

theorem s_Q3_skew_p_536 : FcLB (evalCNF [[10, 11], [13, 16], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_537 : FcLB (evalCNF [[9, 14], [13, 16], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_538 : FcLB (evalCNF [[14], [10, 11], [13, 16]]) 4 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_34

theorem s_Q3_skew_p_539 : FcLB (evalCNF [[9], [13, 16]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_32

theorem s_Q3_skew_p_540 : FcLB (evalCNF [[9, 14], [13, 16]]) 3 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_539

theorem s_Q3_skew_p_541 : FcLB (evalCNF [[11], [9, 14], [13, 16]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_540

theorem s_Q3_skew_p_542 : FcLB (evalCNF [[14], [13, 16]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_32

theorem s_Q3_skew_p_543 : FcLB (evalCNF [[11], [14], [13, 16]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_542

theorem s_Q3_skew_p_544 : FcLB (evalCNF [[9, 14], [10, 11], [13, 16], [11, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 9) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_536 s_Q3_skew_p_537 s_Q3_skew_p_538 s_Q3_skew_p_541 s_Q3_skew_p_543

theorem s_Q3_skew_p_545 : FcLB (evalCNF [[9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_535 s_Q3_skew_p_544

theorem s_Q3_skew_p_546 : FcLB (evalCNF [[11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_277

theorem s_Q3_skew_p_547 : FcLB (evalCNF [[9, 14], [13, 16], [14, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_548 : FcLB (evalCNF [[8], [9, 14], [13, 16], [14, 16]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_547

theorem s_Q3_skew_p_549 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [13, 16], [14, 16]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_548 s_Q3_skew_p_257

theorem s_Q3_skew_p_550 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [13, 16], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_549

theorem s_Q3_skew_p_551 : FcLB (evalCNF [[10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_549

theorem s_Q3_skew_p_552 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [13, 16], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_277

theorem s_Q3_skew_p_553 : FcLB (evalCNF [[8], [9, 14], [10, 11], [10, 13], [13, 16], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_535

theorem s_Q3_skew_p_554 : FcLB (evalCNF [[8, 9], [9, 14], [10, 11], [13, 16], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_544

theorem s_Q3_skew_p_555 : FcLB (evalCNF [[10], [8, 9], [8, 12], [9, 14]]) 5 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_336

theorem s_Q3_skew_p_556 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 12]]) 7 :=
  cnf_split2 (v := 11) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_555 s_Q3_skew_p_149

theorem s_Q3_skew_p_557 : FcLB (evalCNF [[16], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12]]) 8 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_556

theorem s_Q3_skew_p_558 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_337 s_Q3_skew_p_148

theorem s_Q3_skew_p_559 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14, 16]]) 8 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_558

theorem s_Q3_skew_p_560 : FcLB (evalCNF [[9], [8, 12], [10, 11], [11, 16], [13, 16], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_28

theorem s_Q3_skew_p_561 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [13, 16], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_41

theorem s_Q3_skew_p_562 : FcLB (evalCNF [[13], [8, 9], [8, 12], [9, 14], [10, 11], [11, 14]]) 8 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_558

theorem s_Q3_skew_p_563 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_556

theorem s_Q3_skew_p_564 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]]) 11 :=
  have hn : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] = true := rfl
  have hr0_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 8 false = [[9], [12], [10, 11], [13, 16], [11, 14, 16]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [10, 11], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_8 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 8 true = [[9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] := rfl
  have hr0_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 9 false = [[8], [14], [10, 11], [13, 16], [10, 12, 13]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [10, 11], [13, 16], [10, 12, 13]] = true := rfl
  have hr1_9 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 9 true = [[8, 12], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] := rfl
  have hn1_9 : isNormCNF [[8, 12], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] = true := rfl
  have hr0_10 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 10 false = [[11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16]] := rfl
  have hn0_10 : isNormCNF [[11], [8, 9], [8, 12], [9, 14], [12, 13], [13, 16]] = true := rfl
  have hr1_10 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 10 true = [[8, 9], [8, 12], [9, 14], [13, 16], [11, 14, 16]] := rfl
  have hn1_10 : isNormCNF [[8, 9], [8, 12], [9, 14], [13, 16], [11, 14, 16]] = true := rfl
  have hr0_11 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 11 false = [[10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16]] := rfl
  have hn0_11 : isNormCNF [[10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16]] = true := rfl
  have hr1_11 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 11 true = [[8, 9], [8, 12], [9, 14], [13, 16], [10, 12, 13]] := rfl
  have hn1_11 : isNormCNF [[8, 9], [8, 12], [9, 14], [13, 16], [10, 12, 13]] = true := rfl
  have hr0_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 12 false = [[8], [9, 14], [10, 11], [10, 13], [13, 16], [11, 14, 16]] := rfl
  have hn0_12 : isNormCNF [[8], [9, 14], [10, 11], [10, 13], [13, 16], [11, 14, 16]] = true := rfl
  have hr1_12 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 12 true = [[8, 9], [9, 14], [10, 11], [13, 16], [11, 14, 16]] := rfl
  have hn1_12 : isNormCNF [[8, 9], [9, 14], [10, 11], [13, 16], [11, 14, 16]] = true := rfl
  have hr0_13 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 13 false = [[16], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12]] := rfl
  have hn0_13 : isNormCNF [[16], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12]] = true := rfl
  have hr1_13 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 13 true = [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 14 false = [[9], [8, 12], [10, 11], [11, 16], [13, 16], [10, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[9], [8, 12], [10, 11], [11, 16], [13, 16], [10, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 14 true = [[8, 9], [8, 12], [10, 11], [13, 16], [10, 12, 13]] := rfl
  have hn1_14 : isNormCNF [[8, 9], [8, 12], [10, 11], [13, 16], [10, 12, 13]] = true := rfl
  have hr0_16 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 16 false = [[13], [8, 9], [8, 12], [9, 14], [10, 11], [11, 14]] := rfl
  have hn0_16 : isNormCNF [[13], [8, 9], [8, 12], [9, 14], [10, 11], [11, 14]] = true := rfl
  have hr1_16 : restrictCNF [[8, 9], [8, 12], [9, 14], [10, 11], [13, 16], [10, 12, 13], [11, 14, 16]] 16 true = [[8, 9], [8, 12], [9, 14], [10, 11], [10, 12, 13]] := rfl
  have hn1_16 : isNormCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 12, 13]] = true := rfl
  cnf_first_gate (vs := [8, 9, 10, 11, 12, 13, 14, 16]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km3 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km2_d2 hn hn0_8 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km2_d2 hn hn0_8 hr0_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_557) (fg_km2_d2 hn hn0_8 hr0_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_559) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_560) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_561) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_562) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_563) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_545)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km2_d2 hn hn0_9 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km2_d2 hn hn0_9 hr0_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_557) (fg_km2_d2 hn hn0_9 hr0_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_559) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_560) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_561) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_562) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_563) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_42)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn0_11 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn1_11 hr1_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn0_12 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn1_12 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn0_13 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn1_13 hr1_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn0_14 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn1_14 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_546) (fg_km1_d2 hn hn0_16 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550) (fg_km1_d2 hn hn1_16 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_550)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn0_12 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552) (fg_km1_d2 hn hn1_12 hr1_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn0_13 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552) (fg_km1_d2 hn hn1_13 hr1_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn0_14 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552) (fg_km1_d2 hn hn1_14 hr1_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_551) (fg_km1_d2 hn hn0_16 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552) (fg_km1_d2 hn hn1_16 hr1_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_552)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_553) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_554)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_557) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_557) (fg_km1_d2 hn hn0_14 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_559) (fg_km1_d2 hn hn1_14 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_559)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_557) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_557) (fg_km1_d2 hn hn0_16 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_559) (fg_km1_d2 hn hn1_16 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_559)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_560) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_560) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_561) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_561)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_565 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [13, 16], [9, 14, 15], [10, 12, 13], [11, 14, 16]]) 12 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_564

theorem s_Q3_skew_p_566 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [7, 13, 16], [9, 14, 15], [10, 12, 13], [11, 14, 16]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_565

theorem s_Q3_skew_p_567 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [7, 13, 16], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16]]) 14 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_566

theorem s_Q3_skew_p_568 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [7, 13, 16], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_567

theorem s_Q3_skew_p_569 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_568

theorem s_Q3_skew_p_570 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_564

theorem s_Q3_skew_p_571 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_570

theorem s_Q3_skew_p_572 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_281

theorem s_Q3_skew_p_573 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_572

theorem s_Q3_skew_p_574 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_549

theorem s_Q3_skew_p_575 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_574

theorem s_Q3_skew_p_576 : FcLB (evalCNF [[10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_575

theorem s_Q3_skew_p_577 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_271

theorem s_Q3_skew_p_578 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_577

theorem s_Q3_skew_p_579 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 12], [14, 16]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_227 s_Q3_skew_p_228

theorem s_Q3_skew_p_580 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_579

theorem s_Q3_skew_p_581 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_580

theorem s_Q3_skew_p_582 : FcLB (evalCNF [[17], [1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_581

theorem s_Q3_skew_p_583 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_577

theorem s_Q3_skew_p_584 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [13, 16], [14, 16], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_270

theorem s_Q3_skew_p_585 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_584

theorem s_Q3_skew_p_586 : FcLB (evalCNF [[6], [1, 10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16], [10, 12, 13]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_585

theorem s_Q3_skew_p_587 : FcLB (evalCNF [[10, 13], [14, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_588 : FcLB (evalCNF [[6, 17], [14, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_589 : FcLB (evalCNF [[10], [14, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_390

theorem s_Q3_skew_p_590 : FcLB (evalCNF [[10, 13], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_589

theorem s_Q3_skew_p_591 : FcLB (evalCNF [[17], [10, 13], [14, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_590

theorem s_Q3_skew_p_592 : FcLB (evalCNF [[14], [6, 17]]) 2 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_303

theorem s_Q3_skew_p_593 : FcLB (evalCNF [[6, 17], [14, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_592

theorem s_Q3_skew_p_594 : FcLB (evalCNF [[13], [6, 17], [14, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_593

theorem s_Q3_skew_p_595 : FcLB (evalCNF [[17], [14, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_390

theorem s_Q3_skew_p_596 : FcLB (evalCNF [[13], [17], [14, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_595

theorem s_Q3_skew_p_597 : FcLB (evalCNF [[6, 17], [10, 13], [14, 16], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_587 s_Q3_skew_p_588 s_Q3_skew_p_591 s_Q3_skew_p_594 s_Q3_skew_p_596

theorem s_Q3_skew_p_598 : FcLB (evalCNF [[6, 17], [14, 16], [10, 12, 13], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_597

theorem s_Q3_skew_p_599 : FcLB (evalCNF [[6, 17], [8, 12], [14, 16], [10, 12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_598

theorem s_Q3_skew_p_600 : FcLB (evalCNF [[1, 10], [6, 17], [14, 16], [10, 12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_598

theorem s_Q3_skew_p_601 : FcLB (evalCNF [[8], [6, 17], [14, 16], [13, 16, 17]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_588

theorem s_Q3_skew_p_602 : FcLB (evalCNF [[6, 17], [8, 12], [14, 16], [13, 16, 17]]) 7 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_601

theorem s_Q3_skew_p_603 : FcLB (evalCNF [[10], [6, 17], [8, 12], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_602

theorem s_Q3_skew_p_604 : FcLB (evalCNF [[1], [6, 17], [14, 16], [13, 16, 17]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_588

theorem s_Q3_skew_p_605 : FcLB (evalCNF [[1, 10], [6, 17], [14, 16], [13, 16, 17]]) 7 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_604

theorem s_Q3_skew_p_606 : FcLB (evalCNF [[12], [1, 10], [6, 17], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_605

theorem s_Q3_skew_p_607 : FcLB (evalCNF [[12], [6, 17], [14, 16], [13, 16, 17]]) 6 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_588

theorem s_Q3_skew_p_608 : FcLB (evalCNF [[10], [12], [6, 17], [14, 16], [13, 16, 17]]) 7 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_607

theorem s_Q3_skew_p_609 : FcLB (evalCNF [[1, 10], [6, 17], [8, 12], [14, 16], [10, 12, 13], [13, 16, 17]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_599 s_Q3_skew_p_600 s_Q3_skew_p_603 s_Q3_skew_p_606 s_Q3_skew_p_608

theorem s_Q3_skew_p_610 : FcLB (evalCNF [[6, 17], [9, 14], [10, 13], [14, 16], [13, 16, 17]]) 8 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_597

theorem s_Q3_skew_p_611 : FcLB (evalCNF [[6, 17], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_610

theorem s_Q3_skew_p_612 : FcLB (evalCNF [[1, 10], [6, 17], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_611

theorem s_Q3_skew_p_613 : FcLB (evalCNF [[1, 10], [6, 17], [9, 14], [10, 13], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_610

theorem s_Q3_skew_p_614 : FcLB (evalCNF [[8], [1, 10], [6, 17], [9, 14], [10, 13], [14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_613

theorem s_Q3_skew_p_615 : FcLB (evalCNF [[1], [6, 17], [8, 9], [9, 14], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_330

theorem s_Q3_skew_p_616 : FcLB (evalCNF [[1, 10], [6, 17], [8, 9], [9, 14], [14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_615

theorem s_Q3_skew_p_617 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [10, 12], [14, 16]]) 8 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_579

theorem s_Q3_skew_p_618 : FcLB (evalCNF [[9, 14], [14, 16], [16, 17]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_619 : FcLB (evalCNF [[8], [9, 14], [14, 16], [16, 17]]) 5 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_618

theorem s_Q3_skew_p_620 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [14, 16], [16, 17]]) 7 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_619 s_Q3_skew_p_328

theorem s_Q3_skew_p_621 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 12], [14, 16], [16, 17]]) 8 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_620

theorem s_Q3_skew_p_622 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [14, 16], [16, 17]]) 10 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_617 s_Q3_skew_p_621

theorem s_Q3_skew_p_623 : FcLB (evalCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [14, 16], [16, 17]]) 11 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_622

theorem s_Q3_skew_p_624 : FcLB (evalCNF [[9], [12], [1, 10], [6, 17], [14, 16], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_606

theorem s_Q3_skew_p_625 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [10, 12, 13], [13, 16, 17]]) 9 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_346

theorem s_Q3_skew_p_626 : FcLB (evalCNF [[1, 10], [6, 17], [8, 9], [8, 12], [10, 12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_625

theorem s_Q3_skew_p_627 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [13, 17], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_345

theorem s_Q3_skew_p_628 : FcLB (evalCNF [[1, 10], [6, 17], [8, 9], [8, 12], [13, 17], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_627

theorem s_Q3_skew_p_629 : FcLB (evalCNF [[14], [1, 10], [6, 17], [8, 9], [8, 12], [13, 17], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 14) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_628

theorem s_Q3_skew_p_630 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 14], [10, 12]]) 7 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_555 s_Q3_skew_p_149

theorem s_Q3_skew_p_631 : FcLB (evalCNF [[1, 10], [8, 9], [8, 12], [9, 14], [10, 12, 13]]) 8 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_630

theorem s_Q3_skew_p_632 : FcLB (evalCNF [[6], [1, 10], [8, 9], [8, 12], [9, 14], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_631

theorem s_Q3_skew_p_633 : FcLB (evalCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_632

theorem s_Q3_skew_p_634 : FcLB (evalCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]]) 13 :=
  have hn : isNormCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 1 false = [[10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]] := rfl
  have hn0_1 : isNormCNF [[10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_1 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 1 true = [[6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] := rfl
  have hr0_6 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 6 false = [[17], [1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]] := rfl
  have hn0_6 : isNormCNF [[17], [1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]] = true := rfl
  have hr1_6 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 6 true = [[1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] := rfl
  have hn1_6 : isNormCNF [[1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 8 false = [[9], [12], [1, 10], [6, 17], [14, 16], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [1, 10], [6, 17], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 8 true = [[1, 10], [6, 17], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] := rfl
  have hn1_8 : isNormCNF [[1, 10], [6, 17], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 9 false = [[8], [14], [1, 10], [6, 17], [10, 12, 13], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [1, 10], [6, 17], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 9 true = [[1, 10], [6, 17], [8, 12], [14, 16], [10, 12, 13], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[1, 10], [6, 17], [8, 12], [14, 16], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 10 false = [[1], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 10 true = [[6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 12 false = [[8], [1, 10], [6, 17], [9, 14], [10, 13], [14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[8], [1, 10], [6, 17], [9, 14], [10, 13], [14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 12 true = [[1, 10], [6, 17], [8, 9], [9, 14], [14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[1, 10], [6, 17], [8, 9], [9, 14], [14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 13 false = [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [14, 16], [16, 17]] := rfl
  have hn0_13 : isNormCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [14, 16], [16, 17]] = true := rfl
  have hr1_13 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 13 true = [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16]] := rfl
  have hn1_13 : isNormCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 14 false = [[9], [16], [1, 10], [6, 17], [8, 12], [10, 12, 13]] := rfl
  have hn0_14 : isNormCNF [[9], [16], [1, 10], [6, 17], [8, 12], [10, 12, 13]] = true := rfl
  have hr1_14 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 14 true = [[1, 10], [6, 17], [8, 9], [8, 12], [10, 12, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[1, 10], [6, 17], [8, 9], [8, 12], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 16 false = [[14], [1, 10], [6, 17], [8, 9], [8, 12], [13, 17], [10, 12, 13]] := rfl
  have hn0_16 : isNormCNF [[14], [1, 10], [6, 17], [8, 9], [8, 12], [13, 17], [10, 12, 13]] = true := rfl
  have hr1_16 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 16 true = [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13]] := rfl
  have hn1_16 : isNormCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13]] = true := rfl
  have hr0_17 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 17 false = [[6], [1, 10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16], [10, 12, 13]] := rfl
  have hn0_17 : isNormCNF [[6], [1, 10], [8, 9], [8, 12], [9, 14], [13, 16], [14, 16], [10, 12, 13]] = true := rfl
  have hr1_17 : restrictCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] 17 true = [[1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]] := rfl
  have hn1_17 : isNormCNF [[1, 10], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 10, 12, 13, 14, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km4 hn hn0_1 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d1 hn hr1_1 rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_576) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_578)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_582) (fg_km4 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_583) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Q3_skew_p_583)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km4 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km2_d2 hn hn0_8 hr0_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) (forall_mem_cons (forall_bool2 (fg_km5 hn hn0_14 hr0_8 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_624 rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km2_d2 hn hn0_8 hr0_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km2_d2 hn hn0_8 hr0_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km4 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_612)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km3 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km2_d2 hn hn0_9 hr0_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km3 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609)) (forall_mem_cons (forall_bool2 (fg_km3 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km2_d2 hn hn0_9 hr0_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km2_d2 hn hn0_9 hr0_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km3 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_609)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km2_d2 hn hn1_10 hr1_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km3 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_10 hr1_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km2_d2 hn hn1_10 hr1_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_284)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn0_13 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616) (fg_km1_d2 hn hn1_13 hr1_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn0_14 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616) (fg_km1_d2 hn hn1_14 hr1_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn0_16 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616) (fg_km1_d2 hn hn1_16 hr1_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_614) (fg_km1_d2 hn hn0_17 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616) (fg_km1_d2 hn hn1_17 hr1_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_616)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km3 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km2_d2 hn hn1_13 hr1_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km2_d2 hn hn1_13 hr1_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_623)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km2_d2 hn hn0_14 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633) (fg_km1_d2 hn hn0_16 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626) (fg_km1_d2 hn hn1_16 hr1_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km4 hn hn0_14 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_586) (fg_km1_d2 hn hn0_17 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626) (fg_km1_d2 hn hn1_17 hr1_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_626)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_629) (fg_km1_d2 hn hn0_17 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633) (fg_km1_d2 hn hn1_17 hr1_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_633)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_635 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_166

theorem s_Q3_skew_p_636 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16]]) 12 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_635

theorem s_Q3_skew_p_637 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_570

theorem s_Q3_skew_p_638 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [13, 16], [1, 10, 11], [10, 12, 13], [11, 14, 16]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_564

theorem s_Q3_skew_p_639 : FcLB (evalCNF [[6], [8, 9], [8, 12], [9, 14], [13, 16], [1, 10, 11], [10, 12, 13], [11, 14, 16]]) 13 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_638

theorem s_Q3_skew_p_640 : FcLB (evalCNF [[10, 11], [10, 13], [11, 16]]) 4 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_641 : FcLB (evalCNF [[17], [10, 11], [10, 13], [11, 16]]) 5 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_640

theorem s_Q3_skew_p_642 : FcLB (evalCNF [[10, 11], [10, 13], [11, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_643 : FcLB (evalCNF [[6, 17], [10, 11], [10, 13], [11, 16], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_641 s_Q3_skew_p_642

theorem s_Q3_skew_p_644 : FcLB (evalCNF [[10, 13], [11, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_645 : FcLB (evalCNF [[6, 17], [11, 16], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_646 : FcLB (evalCNF [[10], [11, 16]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_298

theorem s_Q3_skew_p_647 : FcLB (evalCNF [[10, 13], [11, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_646

theorem s_Q3_skew_p_648 : FcLB (evalCNF [[17], [10, 13], [11, 16]]) 4 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_647

theorem s_Q3_skew_p_649 : FcLB (evalCNF [[11], [6, 17]]) 2 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_303

theorem s_Q3_skew_p_650 : FcLB (evalCNF [[6, 17], [11, 16]]) 3 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_649

theorem s_Q3_skew_p_651 : FcLB (evalCNF [[13], [6, 17], [11, 16]]) 4 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_650

theorem s_Q3_skew_p_652 : FcLB (evalCNF [[17], [11, 16]]) 2 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_298

theorem s_Q3_skew_p_653 : FcLB (evalCNF [[13], [17], [11, 16]]) 3 :=
  cnf_pin1 (v := 13) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_652

theorem s_Q3_skew_p_654 : FcLB (evalCNF [[6, 17], [10, 13], [11, 16], [13, 16, 17]]) 7 :=
  cnf_f1_pair_cc (v1 := 6) (v2 := 10) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_644 s_Q3_skew_p_645 s_Q3_skew_p_648 s_Q3_skew_p_651 s_Q3_skew_p_653

theorem s_Q3_skew_p_655 : FcLB (evalCNF [[6, 17], [10, 13], [11, 16], [1, 10, 11], [13, 16, 17]]) 9 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_643 s_Q3_skew_p_654

theorem s_Q3_skew_p_656 : FcLB (evalCNF [[6, 17], [10, 13], [1, 10, 11], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_655

theorem s_Q3_skew_p_657 : FcLB (evalCNF [[6, 17], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_656

theorem s_Q3_skew_p_658 : FcLB (evalCNF [[6, 17], [8, 12], [10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_43

theorem s_Q3_skew_p_659 : FcLB (evalCNF [[6, 17], [8, 12], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_658

theorem s_Q3_skew_p_660 : FcLB (evalCNF [[9, 14], [10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_545

theorem s_Q3_skew_p_661 : FcLB (evalCNF [[6, 17], [9, 14], [10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_660

theorem s_Q3_skew_p_662 : FcLB (evalCNF [[6, 17], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_661

theorem s_Q3_skew_p_663 : FcLB (evalCNF [[6, 17], [9, 14], [10, 13], [1, 10, 11], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_656

theorem s_Q3_skew_p_664 : FcLB (evalCNF [[8], [6, 17], [9, 14], [10, 13], [1, 10, 11], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_663

theorem s_Q3_skew_p_665 : FcLB (evalCNF [[6, 17], [8, 9], [9, 14], [1, 10, 11], [11, 14, 16], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_332

theorem s_Q3_skew_p_666 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_165

theorem s_Q3_skew_p_667 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12], [11, 14]]) 9 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_164

theorem s_Q3_skew_p_668 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [10, 12], [16, 17], [11, 14, 16]]) 10 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_667

theorem s_Q3_skew_p_669 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12], [16, 17], [11, 14, 16]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_666 s_Q3_skew_p_668

theorem s_Q3_skew_p_670 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [16, 17], [1, 10, 11], [11, 14, 16]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_669

theorem s_Q3_skew_p_671 : FcLB (evalCNF [[6, 17], [11, 16], [1, 10, 11], [10, 12, 13], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 12) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_655

theorem s_Q3_skew_p_672 : FcLB (evalCNF [[6, 17], [8, 12], [11, 16], [1, 10, 11], [10, 12, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_671

theorem s_Q3_skew_p_673 : FcLB (evalCNF [[9], [6, 17], [8, 12], [11, 16], [1, 10, 11], [10, 12, 13], [13, 16, 17]]) 12 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_672

theorem s_Q3_skew_p_674 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [1, 10, 11], [10, 12, 13], [13, 16, 17]]) 11 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_626

theorem s_Q3_skew_p_675 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [10, 12, 13]]) 9 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_164

theorem s_Q3_skew_p_676 : FcLB (evalCNF [[17], [8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 17) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_675

theorem s_Q3_skew_p_677 : FcLB (evalCNF [[8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [13, 17], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_667

theorem s_Q3_skew_p_678 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 11], [11, 14], [13, 17], [10, 12, 13]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_676 s_Q3_skew_p_677

theorem s_Q3_skew_p_679 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [13, 17], [1, 10, 11], [10, 12, 13]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_678

theorem s_Q3_skew_p_680 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 15 :=
  have hn : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_1 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 1 false = [[6, 17], [8, 9], [8, 12], [9, 14], [10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hr1_1 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 1 true = [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_1 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_6 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 6 false = [[17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16]] := rfl
  have hn0_6 : isNormCNF [[17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16]] = true := rfl
  have hr1_6 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 6 true = [[8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_6 : isNormCNF [[8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_8 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 8 false = [[9], [12], [6, 17], [1, 10, 11], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_8 : isNormCNF [[9], [12], [6, 17], [1, 10, 11], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_8 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 8 true = [[6, 17], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_8 : isNormCNF [[6, 17], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_9 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 9 false = [[8], [14], [6, 17], [1, 10, 11], [10, 12, 13], [13, 16, 17]] := rfl
  have hn0_9 : isNormCNF [[8], [14], [6, 17], [1, 10, 11], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr1_9 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 9 true = [[6, 17], [8, 12], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_9 : isNormCNF [[6, 17], [8, 12], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_10 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 10 false = [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_10 : isNormCNF [[1, 11], [6, 17], [8, 9], [8, 12], [9, 14], [12, 13], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_10 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 10 true = [[6, 17], [8, 9], [8, 12], [9, 14], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_10 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_11 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 11 false = [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] := rfl
  have hn0_11 : isNormCNF [[1, 10], [6, 17], [8, 9], [8, 12], [9, 14], [14, 16], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr1_11 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 11 true = [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13], [13, 16, 17]] := rfl
  have hn1_11 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_12 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 12 false = [[8], [6, 17], [9, 14], [10, 13], [1, 10, 11], [11, 14, 16], [13, 16, 17]] := rfl
  have hn0_12 : isNormCNF [[8], [6, 17], [9, 14], [10, 13], [1, 10, 11], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr1_12 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 12 true = [[6, 17], [8, 9], [9, 14], [1, 10, 11], [11, 14, 16], [13, 16, 17]] := rfl
  have hn1_12 : isNormCNF [[6, 17], [8, 9], [9, 14], [1, 10, 11], [11, 14, 16], [13, 16, 17]] = true := rfl
  have hr0_13 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 13 false = [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [16, 17], [1, 10, 11], [11, 14, 16]] := rfl
  have hn0_13 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [10, 12], [16, 17], [1, 10, 11], [11, 14, 16]] = true := rfl
  have hr1_13 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 13 true = [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [11, 14, 16]] := rfl
  have hn1_13 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [11, 14, 16]] = true := rfl
  have hr0_14 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 14 false = [[9], [6, 17], [8, 12], [11, 16], [1, 10, 11], [10, 12, 13], [13, 16, 17]] := rfl
  have hn0_14 : isNormCNF [[9], [6, 17], [8, 12], [11, 16], [1, 10, 11], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr1_14 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 14 true = [[6, 17], [8, 9], [8, 12], [1, 10, 11], [10, 12, 13], [13, 16, 17]] := rfl
  have hn1_14 : isNormCNF [[6, 17], [8, 9], [8, 12], [1, 10, 11], [10, 12, 13], [13, 16, 17]] = true := rfl
  have hr0_16 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 16 false = [[6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [13, 17], [1, 10, 11], [10, 12, 13]] := rfl
  have hn0_16 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [11, 14], [13, 17], [1, 10, 11], [10, 12, 13]] = true := rfl
  have hr1_16 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 16 true = [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13]] := rfl
  have hn1_16 : isNormCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13]] = true := rfl
  have hr0_17 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 17 false = [[6], [8, 9], [8, 12], [9, 14], [13, 16], [1, 10, 11], [10, 12, 13], [11, 14, 16]] := rfl
  have hn0_17 : isNormCNF [[6], [8, 9], [8, 12], [9, 14], [13, 16], [1, 10, 11], [10, 12, 13], [11, 14, 16]] = true := rfl
  have hr1_17 : restrictCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [13, 16, 17]] 17 true = [[8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16]] := rfl
  have hn1_17 : isNormCNF [[8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16]] = true := rfl
  cnf_first_gate (vs := [1, 6, 8, 9, 10, 11, 12, 13, 14, 16, 17]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km4 hn hn1_1 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d1 hn hr0_1 rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_11 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km4 hn hn1_1 hr1_1 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_12 hr0_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_12 hr1_1 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_12 hr1_1 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_13 hr0_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_13 hr1_1 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_13 hr1_1 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_14 hr0_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_14 hr1_1 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_14 hr1_1 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_16 hr0_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_16 hr1_1 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_16 hr1_1 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn1_17 hr0_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_571) (fg_km1_d2 hn hn0_17 hr1_1 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573) (fg_km1_d2 hn hn1_17 hr1_1 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_573)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_10 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_10 hr1_6 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_11 hr0_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_11 hr1_6 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_11 hr1_6 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_12 hr0_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_12 hr1_6 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_12 hr1_6 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_13 hr0_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_13 hr1_6 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_13 hr1_6 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_14 hr0_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_14 hr1_6 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_14 hr1_6 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn1_16 hr0_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km1_d2 hn hn0_16 hr1_6 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d2 hn hn1_16 hr1_6 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_636) (fg_km4 hn hn0_6 hr0_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km1_d2 hn hn0_17 hr1_6 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_637) (fg_km1_d1 hn hr1_6 rfl (le_of_ble rfl) s_Q3_skew_p_637)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km9' (dx := 2) (dy := 2) (cv := true) (dv := true) hn hn1_8 hr0_8 hr0_9 hr1_8 rfl (Or.inr ⟨rfl, hn0_9, rfl⟩) (Or.inr ⟨rfl, hn0_8, rfl⟩) rfl (le_of_ble rfl) s_Q3_skew_p_657) (fg_km2_d2 hn hn0_8 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km4 hn hn0_8 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn0_10 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_10 hr1_8 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km4 hn hn0_8 hr0_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn0_11 hr1_8 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_11 hr1_8 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km6 hn hn0_8 hr0_8 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_665 rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km1_d2 hn hn0_12 hr1_8 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_12 hr1_8 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km4 hn hn0_8 hr0_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km1_d2 hn hn0_13 hr1_8 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_13 hr1_8 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km6 hn hn0_8 hr0_8 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_674 rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km1_d2 hn hn0_14 hr1_8 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_14 hr1_8 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km4 hn hn0_8 hr0_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km1_d2 hn hn0_16 hr1_8 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_16 hr1_8 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km4 hn hn0_8 hr0_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km1_d2 hn hn0_17 hr1_8 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662) (fg_km1_d2 hn hn1_17 hr1_8 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_662)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km4 hn hn0_9 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn0_10 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_10 hr1_9 hr1_10 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km4 hn hn0_9 hr0_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn0_11 hr1_9 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_11 hr1_9 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km6 hn hn0_9 hr0_9 hr1_12 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_665 rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km1_d2 hn hn0_12 hr1_9 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_12 hr1_9 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km4 hn hn0_9 hr0_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km1_d2 hn hn0_13 hr1_9 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_13 hr1_9 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km6 hn hn0_9 hr0_9 hr1_14 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_674 rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km1_d2 hn hn0_14 hr1_9 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_14 hr1_9 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km4 hn hn0_9 hr0_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km1_d2 hn hn0_16 hr1_9 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_16 hr1_9 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) (forall_mem_cons (forall_bool2 (fg_km2_d2 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km4 hn hn0_9 hr0_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km1_d2 hn hn0_17 hr1_9 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659) (fg_km1_d2 hn hn1_17 hr1_9 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_659)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_11 hr0_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_10 hr1_10 hr0_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km3 hn hn1_11 hr0_10 hr1_11 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_10 hr1_10 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km3 hn hn1_12 hr0_10 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_10 hr1_10 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km3 hn hn1_13 hr0_10 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_10 hr1_10 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km3 hn hn1_14 hr0_10 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_10 hr1_10 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km3 hn hn1_16 hr0_10 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km1_d2 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357) (fg_km2_d2 hn hn1_10 hr1_10 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km3 hn hn1_17 hr0_10 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_357)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_12 hr0_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km2_d2 hn hn1_11 hr1_11 hr0_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km3 hn hn1_12 hr0_11 hr1_12 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km2_d2 hn hn1_11 hr1_11 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km3 hn hn1_13 hr0_11 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km2_d2 hn hn1_11 hr1_11 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km3 hn hn1_14 hr0_11 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km2_d2 hn hn1_11 hr1_11 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km3 hn hn1_16 hr0_11 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km1_d2 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634) (fg_km2_d2 hn hn1_11 hr1_11 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km3 hn hn1_17 hr0_11 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_634)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_13 hr0_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km1_d2 hn hn1_13 hr0_12 hr1_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km2_d2 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km4 hn hn1_12 hr1_12 hr0_13 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km1_d2 hn hn1_14 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km2_d2 hn hn1_12 hr1_12 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km5 hn hn1_14 hr1_12 hr0_12 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_665 rfl (le_of_ble rfl) s_Q3_skew_p_664)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km1_d2 hn hn1_16 hr0_12 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km2_d2 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km4 hn hn1_12 hr1_12 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km1_d2 hn hn1_17 hr0_12 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_664) (fg_km2_d2 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km4 hn hn1_12 hr1_12 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_14 hr0_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km1_d2 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km2_d2 hn hn1_13 hr1_13 hr0_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km3 hn hn1_14 hr0_13 hr1_14 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km1_d2 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km2_d2 hn hn1_13 hr1_13 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km3 hn hn1_16 hr0_13 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km1_d2 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670) (fg_km2_d2 hn hn1_13 hr1_13 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km3 hn hn1_17 hr0_13 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_670)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_16 hr0_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km1_d2 hn hn1_16 hr0_14 hr1_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km2_d2 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km4 hn hn1_14 hr1_14 hr0_16 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km1_d2 hn hn1_17 hr0_14 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_673) (fg_km2_d2 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km4 hn hn1_14 hr1_14 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_17 hr0_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km1_d2 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679) (fg_km2_d2 hn hn1_16 hr1_16 hr0_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_639) (fg_km3 hn hn1_17 hr0_16 hr1_17 rfl rfl (le_of_ble rfl) s_Q3_skew_p_679)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_Q3_skew_p_681 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [11, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_680

theorem s_Q3_skew_p_682 : FcLB (evalCNF [[6, 17], [8, 9], [8, 12], [9, 14], [1, 10, 11], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_681

theorem s_Q3_skew_p_683 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [10, 11], [7, 13, 16], [9, 14, 15], [10, 12, 13], [11, 14, 16]]) 14 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_566

theorem s_Q3_skew_p_684 : FcLB (evalCNF [[12], [6, 15], [8, 9], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_399

theorem s_Q3_skew_p_685 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [14, 16], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_399

theorem s_Q3_skew_p_686 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [14, 16], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 13) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_684 s_Q3_skew_p_685

theorem s_Q3_skew_p_687 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [14, 16], [7, 13, 16], [9, 14, 15]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_364 s_Q3_skew_p_686

theorem s_Q3_skew_p_688 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [12, 13], [7, 13, 16], [9, 14, 15], [11, 14, 16]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_687

theorem s_Q3_skew_p_689 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [7, 13, 16], [9, 14, 15], [10, 12, 13], [11, 14, 16]]) 14 :=
  cnf_pin1 (v := 10) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_688

theorem s_Q3_skew_p_690 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [1, 10, 11], [7, 13, 16], [9, 14, 15], [10, 12, 13], [11, 14, 16]]) 16 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_683 s_Q3_skew_p_689

theorem s_Q3_skew_p_691 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [1, 10, 11], [7, 13, 16], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_690

theorem s_Q3_skew_p_692 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 15 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_198

theorem s_Q3_skew_p_693 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [13, 16, 17], [5, 11, 14, 16]]) 16 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_692

theorem s_Q3_skew_p_694 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [13, 16, 17], [5, 11, 14, 16]]) 17 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_693

theorem s_Q3_skew_p_695 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [10, 12], [11, 14], [9, 14, 15]]) 9 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_164

theorem s_Q3_skew_p_696 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [10, 11], [10, 12], [11, 14], [9, 14, 15]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_695

theorem s_Q3_skew_p_697 : FcLB (evalCNF [[12], [6, 15], [8, 9], [11, 14], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_416

theorem s_Q3_skew_p_698 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [10, 12], [11, 14], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_697 s_Q3_skew_p_434

theorem s_Q3_skew_p_699 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [10, 12], [11, 14], [1, 10, 11], [9, 14, 15]]) 12 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_696 s_Q3_skew_p_698

theorem s_Q3_skew_p_700 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [11, 14], [1, 10, 11], [9, 14, 15], [10, 12, 13]]) 13 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_699

theorem s_Q3_skew_p_701 : FcLB (evalCNF [[6, 15], [8, 9], [8, 12], [1, 10, 11], [5, 11, 14], [9, 14, 15], [10, 12, 13]]) 14 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_700

theorem s_Q3_skew_p_702 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [5, 11, 14], [6, 15, 17], [9, 14, 15], [10, 12, 13]]) 15 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_701

theorem s_Q3_skew_p_703 : FcLB (evalCNF [[8, 9], [8, 12], [1, 10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16]]) 16 :=
  cnf_pin1 (v := 16) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_702

theorem s_Q3_skew_p_704 : FcLB (evalCNF [[8, 9], [8, 12], [10, 11], [10, 12], [15, 17], [7, 16, 17], [9, 14, 15], [11, 14, 16]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_141

theorem s_Q3_skew_p_705 : FcLB (evalCNF [[8, 9], [8, 12], [14, 16], [15, 17], [16, 17], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_73

theorem s_Q3_skew_p_706 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [14, 16], [15, 17], [16, 17], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_218 s_Q3_skew_p_705

theorem s_Q3_skew_p_707 : FcLB (evalCNF [[12], [8, 9], [14, 16], [15, 17], [9, 14, 15]]) 8 :=
  cnf_pin1 (v := 12) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_85

theorem s_Q3_skew_p_708 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [14, 16], [15, 17], [9, 14, 15]]) 10 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_707 s_Q3_skew_p_219

theorem s_Q3_skew_p_709 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [14, 16], [15, 17], [7, 16, 17], [9, 14, 15]]) 12 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_706 s_Q3_skew_p_708

theorem s_Q3_skew_p_710 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [15, 17], [7, 16, 17], [9, 14, 15], [11, 14, 16]]) 13 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_709

theorem s_Q3_skew_p_711 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [15, 17], [1, 10, 11], [7, 16, 17], [9, 14, 15], [11, 14, 16]]) 15 :=
  cnf_split2 (v := 1) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_704 s_Q3_skew_p_710

theorem s_Q3_skew_p_712 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [1, 10, 11], [6, 15, 17], [7, 16, 17], [9, 14, 15], [11, 14, 16]]) 16 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_711

theorem s_Q3_skew_p_713 : FcLB (evalCNF [[8, 9], [8, 12], [10, 12], [1, 10, 11], [6, 15, 17], [7, 16, 17], [9, 14, 15], [5, 11, 14, 16]]) 17 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_712

theorem s_Q3_skew_p_714 : FcLB (evalCNF [[10, 11], [10, 13], [13, 16], [14, 15], [11, 14, 16]]) 7 :=
  cnf_split2 (v := 15) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_533 s_Q3_skew_p_534

theorem s_Q3_skew_p_715 : FcLB (evalCNF [[13, 16], [14, 15], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_716 : FcLB (evalCNF [[10, 11], [14, 15], [11, 14, 16]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_717 : FcLB (evalCNF [[13, 16], [14, 15]]) 3 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_542

theorem s_Q3_skew_p_718 : FcLB (evalCNF [[11], [13, 16], [14, 15]]) 4 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_717

theorem s_Q3_skew_p_719 : FcLB (evalCNF [[14]]) 0 :=
  cnf_triv [[14]]

theorem s_Q3_skew_p_720 : FcLB (evalCNF [[14, 15]]) 1 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_719

theorem s_Q3_skew_p_721 : FcLB (evalCNF [[10], [14, 15]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_720

theorem s_Q3_skew_p_722 : FcLB (evalCNF [[10, 11], [14, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_721

theorem s_Q3_skew_p_723 : FcLB (evalCNF [[16], [10, 11], [14, 15]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_722

theorem s_Q3_skew_p_724 : FcLB (evalCNF [[16], [14, 15]]) 2 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_720

theorem s_Q3_skew_p_725 : FcLB (evalCNF [[11], [16], [14, 15]]) 3 :=
  cnf_pin1 (v := 11) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_724

theorem s_Q3_skew_p_726 : FcLB (evalCNF [[10, 11], [13, 16], [14, 15], [11, 14, 16]]) 7 :=
  cnf_f1_pair_cc (v1 := 10) (v2 := 13) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_Q3_skew_p_715 s_Q3_skew_p_716 s_Q3_skew_p_718 s_Q3_skew_p_723 s_Q3_skew_p_725

theorem s_Q3_skew_p_727 : FcLB (evalCNF [[10, 11], [13, 16], [14, 15], [10, 12, 13], [11, 14, 16]]) 9 :=
  cnf_split2 (v := 12) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_714 s_Q3_skew_p_726

theorem s_Q3_skew_p_728 : FcLB (evalCNF [[10, 11], [14, 15], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 10 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_727

theorem s_Q3_skew_p_729 : FcLB (evalCNF [[10, 11], [14, 15], [6, 15, 17], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 12 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_23 s_Q3_skew_p_728

theorem s_Q3_skew_p_730 : FcLB (evalCNF [[10, 11], [14, 15], [6, 15, 17], [10, 12, 13], [11, 14, 16], [7, 13, 16, 17]]) 13 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_729

theorem s_Q3_skew_p_731 : FcLB (evalCNF [[10, 11], [14, 15], [6, 15, 17], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_730

theorem s_Q3_skew_p_732 : FcLB (evalCNF [[14, 15], [1, 10, 11], [6, 15, 17], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_731

theorem s_Q3_skew_p_733 : FcLB (evalCNF [[8], [14, 15], [1, 10, 11], [6, 15, 17], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_732

theorem s_Q3_skew_p_734 : FcLB (evalCNF [[8, 12], [10, 11], [13, 16], [5, 11, 16], [10, 12, 13]]) 9 :=
  cnf_split2 (v := 5) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_28 s_Q3_skew_p_41

theorem s_Q3_skew_p_735 : FcLB (evalCNF [[8, 12], [10, 11], [5, 11, 16], [7, 13, 16], [10, 12, 13]]) 10 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_734

theorem s_Q3_skew_p_736 : FcLB (evalCNF [[8, 12], [10, 11], [5, 11, 16], [10, 12, 13], [7, 13, 16, 17]]) 11 :=
  cnf_pin1 (v := 17) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_735

theorem s_Q3_skew_p_737 : FcLB (evalCNF [[6, 17], [8, 12], [10, 11], [5, 11, 16], [10, 12, 13], [7, 13, 16, 17]]) 12 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_736

theorem s_Q3_skew_p_738 : FcLB (evalCNF [[6, 17], [8, 12], [1, 10, 11], [5, 11, 16], [10, 12, 13], [7, 13, 16, 17]]) 13 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_737

theorem s_Q3_skew_p_739 : FcLB (evalCNF [[8, 12], [1, 10, 11], [5, 11, 16], [6, 15, 17], [10, 12, 13], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 15) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_738

theorem s_Q3_skew_p_740 : FcLB (evalCNF [[8, 12], [1, 10, 11], [6, 15, 17], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 14) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_739

theorem s_Q3_skew_p_741 : FcLB (evalCNF [[10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [11, 14, 16], [13, 16, 17]]) 13 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_729

theorem s_Q3_skew_p_742 : FcLB (evalCNF [[10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [11, 14, 16], [7, 13, 16, 17]]) 14 :=
  cnf_pin1 (v := 7) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_741

theorem s_Q3_skew_p_743 : FcLB (evalCNF [[10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 15 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_742

theorem s_Q3_skew_p_744 : FcLB (evalCNF [[1, 10, 11], [6, 15, 17], [9, 14, 15], [10, 12, 13], [5, 11, 14, 16], [7, 13, 16, 17]]) 16 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_743

theorem s_Q3_skew_p_745 : FcLB (evalCNF [[10, 13], [14, 15], [14, 16], [15, 17], [13, 16, 17]]) 7 :=
  cnf_split2 (v := 10) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_Q3_skew_p_203 s_Q3_skew_p_204

theorem s_Q3_skew_p_746 : FcLB (evalCNF [[10, 13], [15, 17], [13, 16, 17]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_Q3_skew_p_747 : FcLB (evalCNF [[10], [15, 17]]) 2 :=
  cnf_pin1 (v := 10) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_77

theorem s_Q3_skew_p_748 : FcLB (evalCNF [[10, 13], [15, 17]]) 3 :=
  cnf_pin1 (v := 13) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_747

theorem s_Q3_skew_p_749 : FcLB (evalCNF [[16], [10, 13], [15, 17]]) 4 :=
  cnf_pin1 (v := 16) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_Q3_skew_p_748

end FcKernel.Certs
