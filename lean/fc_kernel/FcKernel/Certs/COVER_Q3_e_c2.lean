import FcKernel.CertHelpers
import FcKernel.Certs.COVER_Q3_e_c0
import FcKernel.Certs.COVER_Q3_e_c1

namespace FcKernel.Certs

theorem s_COVER_Q3_e_500 : FcLB (evalCNF [[2, 3], [7, 8], [3, 7, 9]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_501 : FcLB (evalCNF [[6, 9], [7, 8]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_426

theorem s_COVER_Q3_e_502 : FcLB (evalCNF [[3], [6, 9], [7, 8]]) 4 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_501

theorem s_COVER_Q3_e_503 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_e_504 : FcLB (evalCNF [[7, 8]]) 1 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_503

theorem s_COVER_Q3_e_505 : FcLB (evalCNF [[2], [7, 8]]) 2 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_504

theorem s_COVER_Q3_e_506 : FcLB (evalCNF [[2, 3], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_505

theorem s_COVER_Q3_e_507 : FcLB (evalCNF [[9], [2, 3], [7, 8]]) 4 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_506

theorem s_COVER_Q3_e_508 : FcLB (evalCNF [[9], [7, 8]]) 2 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_504

theorem s_COVER_Q3_e_509 : FcLB (evalCNF [[3], [9], [7, 8]]) 3 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_508

theorem s_COVER_Q3_e_510 : FcLB (evalCNF [[2, 3], [6, 9], [7, 8], [3, 7, 9]]) 7 :=
  cnf_f1_pair_cc (v1 := 2) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_499 s_COVER_Q3_e_500 s_COVER_Q3_e_502 s_COVER_Q3_e_507 s_COVER_Q3_e_509

theorem s_COVER_Q3_e_511 : FcLB (evalCNF [[2, 3], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_498 s_COVER_Q3_e_510

theorem s_COVER_Q3_e_512 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_511

theorem s_COVER_Q3_e_513 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_512

theorem s_COVER_Q3_e_514 : FcLB (evalCNF [[0], [2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_512

theorem s_COVER_Q3_e_515 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_496

theorem s_COVER_Q3_e_516 : FcLB (evalCNF [[0, 1], [1, 8], [4, 6], [5, 8], [0, 4, 5]]) 7 :=
  cnf_split2 (v := 6) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_361 s_COVER_Q3_e_362

theorem s_COVER_Q3_e_517 : FcLB (evalCNF [[4, 6], [5, 8], [0, 4, 5]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_518 : FcLB (evalCNF [[4, 6], [5, 8]]) 3 :=
  cnf_pin1 (v := 6) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_374

theorem s_COVER_Q3_e_519 : FcLB (evalCNF [[0], [4, 6], [5, 8]]) 4 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_518

theorem s_COVER_Q3_e_520 : FcLB (evalCNF [[0, 1], [4, 6], [5, 8], [0, 4, 5]]) 7 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 6) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_517 s_COVER_Q3_e_365 s_COVER_Q3_e_519 s_COVER_Q3_e_373 s_COVER_Q3_e_375

theorem s_COVER_Q3_e_521 : FcLB (evalCNF [[0, 1], [4, 6], [5, 8], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 7) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_516 s_COVER_Q3_e_520

theorem s_COVER_Q3_e_522 : FcLB (evalCNF [[0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 9) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_521

theorem s_COVER_Q3_e_523 : FcLB (evalCNF [[3], [0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 3) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_522

theorem s_COVER_Q3_e_524 : FcLB (evalCNF [[0, 1], [0, 5], [5, 8], [7, 9], [1, 7, 8]]) 7 :=
  cnf_split2 (v := 9) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_462 s_COVER_Q3_e_463

theorem s_COVER_Q3_e_525 : FcLB (evalCNF [[5, 8], [7, 9], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_526 : FcLB (evalCNF [[0, 1], [7, 9], [1, 7, 8]]) 5 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_527 : FcLB (evalCNF [[7]]) 0 :=
  cnf_triv [[7]]

theorem s_COVER_Q3_e_528 : FcLB (evalCNF [[7, 9]]) 1 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_527

theorem s_COVER_Q3_e_529 : FcLB (evalCNF [[5], [7, 9]]) 2 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_528

theorem s_COVER_Q3_e_530 : FcLB (evalCNF [[5, 8], [7, 9]]) 3 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_529

theorem s_COVER_Q3_e_531 : FcLB (evalCNF [[1], [5, 8], [7, 9]]) 4 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_530

theorem s_COVER_Q3_e_532 : FcLB (evalCNF [[0], [7, 9]]) 2 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_528

theorem s_COVER_Q3_e_533 : FcLB (evalCNF [[0, 1], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_532

theorem s_COVER_Q3_e_534 : FcLB (evalCNF [[8], [0, 1], [7, 9]]) 4 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_533

theorem s_COVER_Q3_e_535 : FcLB (evalCNF [[8], [7, 9]]) 2 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_528

theorem s_COVER_Q3_e_536 : FcLB (evalCNF [[1], [8], [7, 9]]) 3 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_535

theorem s_COVER_Q3_e_537 : FcLB (evalCNF [[0, 1], [5, 8], [7, 9], [1, 7, 8]]) 7 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_525 s_COVER_Q3_e_526 s_COVER_Q3_e_531 s_COVER_Q3_e_534 s_COVER_Q3_e_536

theorem s_COVER_Q3_e_538 : FcLB (evalCNF [[0, 1], [5, 8], [7, 9], [0, 4, 5], [1, 7, 8]]) 9 :=
  cnf_split2 (v := 4) rfl rfl rfl rfl rfl rfl (le_of_ble rfl) (le_of_ble rfl) s_COVER_Q3_e_524 s_COVER_Q3_e_537

theorem s_COVER_Q3_e_539 : FcLB (evalCNF [[0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]]) 10 :=
  cnf_pin1 (v := 6) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_538

theorem s_COVER_Q3_e_540 : FcLB (evalCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 3) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_539

theorem s_COVER_Q3_e_541 : FcLB (evalCNF [[2], [0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_539

theorem s_COVER_Q3_e_542 : FcLB (evalCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6]]) 11 :=
  cnf_pin1 (v := 2) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_522

theorem s_COVER_Q3_e_543 : FcLB (evalCNF [[2, 3], [2, 6], [5, 8], [6, 9], [7, 8], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_498

theorem s_COVER_Q3_e_544 : FcLB (evalCNF [[0], [2, 3], [2, 6], [5, 8], [6, 9], [7, 8], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_543

theorem s_COVER_Q3_e_545 : FcLB (evalCNF [[0, 1], [1, 7], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_419

theorem s_COVER_Q3_e_546 : FcLB (evalCNF [[5], [0, 1], [1, 7], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_545

theorem s_COVER_Q3_e_547 : FcLB (evalCNF [[0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [3, 7, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_548 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_549 : FcLB (evalCNF [[0], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_418

theorem s_COVER_Q3_e_550 : FcLB (evalCNF [[0, 5], [2, 3], [2, 6], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 5) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_549

theorem s_COVER_Q3_e_551 : FcLB (evalCNF [[0, 1], [0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_544 s_COVER_Q3_e_546 s_COVER_Q3_e_547 s_COVER_Q3_e_548 s_COVER_Q3_e_550

theorem s_COVER_Q3_e_552 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [7, 8], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_510

theorem s_COVER_Q3_e_553 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_552

theorem s_COVER_Q3_e_554 : FcLB (evalCNF [[2, 3], [6, 9], [1, 7, 8], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_428

theorem s_COVER_Q3_e_555 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [1, 7, 8], [3, 7, 9]]) 9 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_554

theorem s_COVER_Q3_e_556 : FcLB (evalCNF [[5], [2, 3], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_420

theorem s_COVER_Q3_e_557 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_556

theorem s_COVER_Q3_e_558 : FcLB (evalCNF [[1], [2, 3], [5, 8], [6, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_557

theorem s_COVER_Q3_e_559 : FcLB (evalCNF [[0], [2, 3], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_420

theorem s_COVER_Q3_e_560 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_559

theorem s_COVER_Q3_e_561 : FcLB (evalCNF [[8], [0, 1], [2, 3], [6, 9], [3, 7, 9]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_560

theorem s_COVER_Q3_e_562 : FcLB (evalCNF [[8], [2, 3], [6, 9], [3, 7, 9]]) 6 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_420

theorem s_COVER_Q3_e_563 : FcLB (evalCNF [[1], [8], [2, 3], [6, 9], [3, 7, 9]]) 7 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_562

theorem s_COVER_Q3_e_564 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_553 s_COVER_Q3_e_555 s_COVER_Q3_e_558 s_COVER_Q3_e_561 s_COVER_Q3_e_563

theorem s_COVER_Q3_e_565 : FcLB (evalCNF [[2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_429

theorem s_COVER_Q3_e_566 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_565

theorem s_COVER_Q3_e_567 : FcLB (evalCNF [[0, 1], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 9) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_474

theorem s_COVER_Q3_e_568 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 2) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_567

theorem s_COVER_Q3_e_569 : FcLB (evalCNF [[2, 3], [3, 9], [4, 5], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_490

theorem s_COVER_Q3_e_570 : FcLB (evalCNF [[1], [2, 3], [3, 9], [4, 5], [5, 8], [6, 9], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_569

theorem s_COVER_Q3_e_571 : FcLB (evalCNF [[0, 1], [0, 4], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_229

theorem s_COVER_Q3_e_572 : FcLB (evalCNF [[8], [0, 1], [0, 4], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_571

theorem s_COVER_Q3_e_573 : FcLB (evalCNF [[1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_574 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 8 :=
  cnf_non_ro rfl (le_of_ble rfl) rfl

theorem s_COVER_Q3_e_575 : FcLB (evalCNF [[1], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_228

theorem s_COVER_Q3_e_576 : FcLB (evalCNF [[1, 8], [2, 3], [3, 9], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_575

theorem s_COVER_Q3_e_577 : FcLB (evalCNF [[0, 1], [1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]]) 11 :=
  cnf_f1_pair_cc (v1 := 0) (v2 := 5) (a1 := true) (a2 := true)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_570 s_COVER_Q3_e_572 s_COVER_Q3_e_573 s_COVER_Q3_e_574 s_COVER_Q3_e_576

theorem s_COVER_Q3_e_578 : FcLB (evalCNF [[2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 8) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_494

theorem s_COVER_Q3_e_579 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_578

theorem s_COVER_Q3_e_580 : FcLB (evalCNF [[1], [2, 3], [4, 5], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_494

theorem s_COVER_Q3_e_581 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6]]) 9 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_580

theorem s_COVER_Q3_e_582 : FcLB (evalCNF [[5], [2, 3], [6, 9], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_230

theorem s_COVER_Q3_e_583 : FcLB (evalCNF [[2, 3], [5, 8], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 8) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_582

theorem s_COVER_Q3_e_584 : FcLB (evalCNF [[0], [2, 3], [5, 8], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_583

theorem s_COVER_Q3_e_585 : FcLB (evalCNF [[0], [2, 3], [6, 9], [2, 4, 6]]) 6 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_230

theorem s_COVER_Q3_e_586 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 1) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_585

theorem s_COVER_Q3_e_587 : FcLB (evalCNF [[5], [0, 1], [2, 3], [6, 9], [2, 4, 6]]) 8 :=
  cnf_pin1 (v := 5) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_586

theorem s_COVER_Q3_e_588 : FcLB (evalCNF [[0], [5], [2, 3], [6, 9], [2, 4, 6]]) 7 :=
  cnf_pin1 (v := 0) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_582

theorem s_COVER_Q3_e_589 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]]) 11 :=
  cnf_f1_pair_cc (v1 := 1) (v2 := 8) (a1 := false) (a2 := false)
    (ne_of_bne rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl
    (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl) (le_of_ble rfl)
    s_COVER_Q3_e_579 s_COVER_Q3_e_581 s_COVER_Q3_e_584 s_COVER_Q3_e_587 s_COVER_Q3_e_588

theorem s_COVER_Q3_e_590 : FcLB (evalCNF [[1], [2, 3], [4, 5], [6, 9], [2, 4, 6], [3, 7, 9]]) 10 :=
  cnf_pin1 (v := 1) (val := true) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_495

theorem s_COVER_Q3_e_591 : FcLB (evalCNF [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]]) 11 :=
  cnf_pin1 (v := 0) (val := false) rfl rfl rfl rfl (le_of_ble rfl) s_COVER_Q3_e_590

theorem s_COVER_Q3_e_592 : FcLB (evalCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]]) 14 :=
  have hn : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 0 false = [[1], [2, 3], [4, 5], [5, 8], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 0 true = [[2, 3], [5, 8], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 1 false = [[0], [2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [5, 8], [6, 9], [7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 1 true = [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 2 false = [[3], [0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [4, 6], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 2 true = [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 3 false = [[2], [0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [5, 8], [6, 9], [7, 9], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 3 true = [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 4 false = [[0, 1], [0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 5], [2, 3], [2, 6], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 4 true = [[0, 1], [2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 5 false = [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_5 : isNormCNF [[8], [0, 1], [0, 4], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 5 true = [[0, 1], [2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 3], [6, 9], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 6 false = [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_6 : isNormCNF [[9], [0, 1], [2, 3], [2, 4], [5, 8], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 6 true = [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [3, 7, 9]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 7 false = [[0, 1], [1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [1, 8], [2, 3], [3, 9], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 7 true = [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [2, 4, 6]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 8 false = [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_8 : isNormCNF [[5], [0, 1], [1, 7], [2, 3], [6, 9], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 8 true = [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 3], [6, 9], [0, 4, 5], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 9 false = [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]] := rfl
  have hn0_9 : isNormCNF [[6], [0, 1], [2, 3], [3, 7], [5, 8], [0, 4, 5], [1, 7, 8]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] 9 true = [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [2, 4, 6]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [2, 3], [5, 8], [0, 4, 5], [1, 7, 8], [2, 4, 6]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_497) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_513)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_514) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_515)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_523) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_540)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_541) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_542)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn0_5 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564) (fg_km1_d2 hn hn1_5 hr1_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn0_6 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564) (fg_km1_d2 hn hn1_6 hr1_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn0_7 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564) (fg_km1_d2 hn hn1_7 hr1_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn0_8 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564) (fg_km1_d2 hn hn1_8 hr1_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_551) (fg_km1_d2 hn hn0_9 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564) (fg_km1_d2 hn hn1_9 hr1_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_564)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn0_6 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566) (fg_km1_d2 hn hn1_6 hr1_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn0_7 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566) (fg_km1_d2 hn hn1_7 hr1_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn0_8 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566) (fg_km1_d2 hn hn1_8 hr1_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_348) (fg_km1_d2 hn hn0_9 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566) (fg_km1_d2 hn hn1_9 hr1_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_566)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km1_d2 hn hn0_7 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_568) (fg_km1_d2 hn hn1_7 hr1_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km1_d2 hn hn0_8 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_568) (fg_km1_d2 hn hn1_8 hr1_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_568)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_408) (fg_km1_d2 hn hn0_9 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_568) (fg_km1_d2 hn hn1_9 hr1_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_568)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_577) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_577) (fg_km1_d2 hn hn0_8 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_589) (fg_km1_d2 hn hn1_8 hr1_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_589)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_577) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_577) (fg_km1_d2 hn hn0_9 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_589) (fg_km1_d2 hn hn1_9 hr1_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_589)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_448) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_448) (fg_km1_d2 hn hn0_9 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_591) (fg_km1_d2 hn hn1_9 hr1_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_591)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem s_COVER_Q3_e_593 : FcLB (evalCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]]) 16 :=
  have hn : isNormCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr0_0 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 0 false = [[1], [2, 3], [4, 5], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hr1_0 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 0 true = [[2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hr0_1 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 1 false = [[0], [2, 3], [7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hn0_1 : isNormCNF [[0], [2, 3], [7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr1_1 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 1 true = [[2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hn1_1 : isNormCNF [[2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr0_2 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 2 false = [[3], [0, 1], [4, 6], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]] := rfl
  have hn0_2 : isNormCNF [[3], [0, 1], [4, 6], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr1_2 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 2 true = [[0, 1], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hn1_2 : isNormCNF [[0, 1], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr0_3 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 3 false = [[2], [0, 1], [7, 9], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]] := rfl
  have hn0_3 : isNormCNF [[2], [0, 1], [7, 9], [0, 4, 5], [1, 7, 8], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr1_3 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 3 true = [[0, 1], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10], [6, 9, 10]] := rfl
  have hn1_3 : isNormCNF [[0, 1], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr0_4 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 4 false = [[0, 1], [0, 5], [2, 3], [2, 6], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hn0_4 : isNormCNF [[0, 1], [0, 5], [2, 3], [2, 6], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr1_4 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 4 true = [[0, 1], [2, 3], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]] := rfl
  have hn1_4 : isNormCNF [[0, 1], [2, 3], [1, 7, 8], [3, 7, 9], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr0_5 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 5 false = [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn0_5 : isNormCNF [[0, 1], [0, 4], [2, 3], [8, 10], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr1_5 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 5 true = [[0, 1], [2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_5 : isNormCNF [[0, 1], [2, 3], [1, 7, 8], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_6 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 6 false = [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] := rfl
  have hn0_6 : isNormCNF [[0, 1], [2, 3], [2, 4], [9, 10], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr1_6 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 6 true = [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] := rfl
  have hn1_6 : isNormCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [3, 7, 9], [5, 8, 10]] = true := rfl
  have hr0_7 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 7 false = [[0, 1], [1, 8], [2, 3], [3, 9], [0, 4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]] := rfl
  have hn0_7 : isNormCNF [[0, 1], [1, 8], [2, 3], [3, 9], [0, 4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr1_7 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 7 true = [[0, 1], [2, 3], [0, 4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]] := rfl
  have hn1_7 : isNormCNF [[0, 1], [2, 3], [0, 4, 5], [2, 4, 6], [5, 8, 10], [6, 9, 10]] = true := rfl
  have hr0_8 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 8 false = [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn0_8 : isNormCNF [[0, 1], [1, 7], [2, 3], [5, 10], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr1_8 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 8 true = [[0, 1], [2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] := rfl
  have hn1_8 : isNormCNF [[0, 1], [2, 3], [0, 4, 5], [2, 4, 6], [3, 7, 9], [6, 9, 10]] = true := rfl
  have hr0_9 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 9 false = [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] := rfl
  have hn0_9 : isNormCNF [[0, 1], [2, 3], [3, 7], [6, 10], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr1_9 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 9 true = [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] := rfl
  have hn1_9 : isNormCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [5, 8, 10]] = true := rfl
  have hr0_10 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 10 false = [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn0_10 : isNormCNF [[0, 1], [2, 3], [5, 8], [6, 9], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  have hr1_10 : restrictCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9], [5, 8, 10], [6, 9, 10]] 10 true = [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] := rfl
  have hn1_10 : isNormCNF [[0, 1], [2, 3], [0, 4, 5], [1, 7, 8], [2, 4, 6], [3, 7, 9]] = true := rfl
  cnf_first_gate (vs := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]) hn rfl (le_of_ble rfl) ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_1 hr0_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_1 hr0_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_1 hr1_0 hr0_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_1 hr1_0 hr1_1 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_2 hr0_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_2 hr1_0 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_2 hr1_0 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_3 hr0_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_3 hr1_0 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_3 hr1_0 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_4 hr0_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_4 hr1_0 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_4 hr1_0 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_5 hr0_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_5 hr1_0 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_5 hr1_0 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_6 hr0_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_6 hr1_0 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_6 hr1_0 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_7 hr0_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_7 hr1_0 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_7 hr1_0 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_8 hr0_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_8 hr1_0 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_8 hr1_0 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_9 hr0_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_9 hr1_0 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_9 hr1_0 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn1_10 hr0_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_43) (fg_km1_d2 hn hn0_10 hr1_0 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87) (fg_km1_d2 hn hn1_10 hr1_0 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_87)) forall_mem_nil)))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_2 hr0_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_2 hr0_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_2 hr1_1 hr0_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_2 hr1_1 hr1_2 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_3 hr0_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_3 hr1_1 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_3 hr1_1 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_4 hr0_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_4 hr1_1 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_4 hr1_1 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_5 hr0_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_5 hr1_1 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_5 hr1_1 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_6 hr0_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_6 hr1_1 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_6 hr1_1 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_7 hr0_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_7 hr1_1 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_7 hr1_1 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_8 hr0_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_8 hr1_1 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_8 hr1_1 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_9 hr0_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_9 hr1_1 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_9 hr1_1 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn1_10 hr0_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_88) (fg_km1_d2 hn hn0_10 hr1_1 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89) (fg_km1_d2 hn hn1_10 hr1_1 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_89)) forall_mem_nil))))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_3 hr0_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_3 hr0_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_3 hr1_2 hr0_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_3 hr1_2 hr1_3 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_4 hr0_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_4 hr1_2 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_4 hr1_2 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_5 hr0_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_5 hr1_2 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_5 hr1_2 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_6 hr0_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_6 hr1_2 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_6 hr1_2 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_7 hr0_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_7 hr1_2 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_7 hr1_2 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_8 hr0_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_8 hr1_2 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_8 hr1_2 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_9 hr0_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_9 hr1_2 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_9 hr1_2 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn1_10 hr0_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_132) (fg_km1_d2 hn hn0_10 hr1_2 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175) (fg_km1_d2 hn hn1_10 hr1_2 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_175)) forall_mem_nil)))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_4 hr0_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_4 hr0_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_4 hr1_3 hr0_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_4 hr1_3 hr1_4 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_5 hr0_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_5 hr1_3 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_5 hr1_3 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_6 hr0_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_6 hr1_3 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_6 hr1_3 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_7 hr0_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_7 hr1_3 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_7 hr1_3 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_8 hr0_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_8 hr1_3 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_8 hr1_3 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_9 hr0_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_9 hr1_3 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_9 hr1_3 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn1_10 hr0_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_176) (fg_km1_d2 hn hn0_10 hr1_3 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177) (fg_km1_d2 hn hn1_10 hr1_3 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_177)) forall_mem_nil))))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_5 hr0_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km1_d2 hn hn1_5 hr0_4 hr1_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km2_d2 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km4 hn hn1_4 hr1_4 hr0_5 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km1_d2 hn hn1_6 hr0_4 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km2_d2 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km4 hn hn1_4 hr1_4 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km1_d2 hn hn1_7 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km2_d2 hn hn1_4 hr1_4 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km5 hn hn1_7 hr1_4 hr0_4 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_413 rfl (le_of_ble rfl) s_COVER_Q3_e_223)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km1_d2 hn hn1_8 hr0_4 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km2_d2 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km4 hn hn1_4 hr1_4 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km1_d2 hn hn1_9 hr0_4 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km2_d2 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km4 hn hn1_4 hr1_4 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km1_d2 hn hn1_10 hr0_4 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_223) (fg_km2_d2 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592) (fg_km4 hn hn1_4 hr1_4 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592)) forall_mem_nil)))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_6 hr0_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km1_d2 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km2_d2 hn hn1_5 hr1_5 hr0_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km3 hn hn1_6 hr0_5 hr1_6 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km1_d2 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km2_d2 hn hn1_5 hr1_5 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km3 hn hn1_7 hr0_5 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km1_d2 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km2_d2 hn hn1_5 hr1_5 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km3 hn hn1_8 hr0_5 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km1_d2 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km2_d2 hn hn1_5 hr1_5 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km3 hn hn1_9 hr0_5 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km1_d2 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351) (fg_km2_d2 hn hn1_5 hr1_5 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592) (fg_km3 hn hn1_10 hr0_5 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_351)) forall_mem_nil))))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_7 hr0_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km1_d2 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km2_d2 hn hn1_6 hr1_6 hr0_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km3 hn hn1_7 hr0_6 hr1_7 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km1_d2 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km2_d2 hn hn1_6 hr1_6 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km3 hn hn1_8 hr0_6 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km1_d2 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km2_d2 hn hn1_6 hr1_6 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km3 hn hn1_9 hr0_6 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km1_d2 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410) (fg_km2_d2 hn hn1_6 hr1_6 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592) (fg_km3 hn hn1_10 hr0_6 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_410)) forall_mem_nil)))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_8 hr0_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km1_d2 hn hn1_8 hr0_7 hr1_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km4 hn hn1_7 hr1_7 hr0_8 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km1_d2 hn hn1_9 hr0_7 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km4 hn hn1_7 hr1_7 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km1_d2 hn hn1_10 hr0_7 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_411) (fg_km2_d2 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592) (fg_km4 hn hn1_7 hr1_7 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592)) forall_mem_nil))), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_9 hr0_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km1_d2 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km2_d2 hn hn1_8 hr1_8 hr0_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km3 hn hn1_9 hr0_8 hr1_9 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450)) (forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km1_d2 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450) (fg_km2_d2 hn hn1_8 hr1_8 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592) (fg_km3 hn hn1_10 hr0_8 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_450)) forall_mem_nil)), ⟨(forall_mem_cons (forall_bool2 (fg_km1_d2 hn hn0_10 hr0_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km1_d2 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489) (fg_km2_d2 hn hn1_9 hr1_9 hr0_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_592) (fg_km3 hn hn1_10 hr0_9 hr1_10 rfl rfl (le_of_ble rfl) s_COVER_Q3_e_489)) forall_mem_nil), ⟨forall_mem_nil, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end FcKernel.Certs
